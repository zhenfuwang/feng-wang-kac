import FengWangKac.BoltzmannHSLhAxis

/-! # Directional integration by parts on a logarithmic slice -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


/-- Polynomial bounds on a test and its increments of length at most one. -/
structure Field (g : Velocity → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  cont : Continuous g
  size : ∀ v, |g v| ≤ M * bracket v ^ 4
  step : ∀ v x, ‖x‖ ≤ 1 → |g (v+x) - g v| ≤ M * bracket v ^ 4 * ‖x‖

def flux (f g : Velocity → ℝ) (ξ v : Velocity) := fderiv ℝ (f*g) v ξ

def quotient (f g : Velocity → ℝ) (ξ : Velocity) (t : ℝ) (v : Velocity) :=
  t⁻¹ * ((f*g) (v+t • ξ)-(f*g) v)

def allowance (C a L M : ℝ) (v : Velocity) :=
  M * (1+2*L) * (bracket v ^ 4 * bell (gaussianCost C a) (a/4) v)

theorem allowance_int (ha : 0 < a) (C L M : ℝ) : Integrable (allowance C a L M) := by
  have h := Continuation.power_bell 2 (show 0 < a/4 by positivity) (gaussianCost C a)
  simp only [Continuation.power_eq,show ∀ v, linearEnergy v = bracket v ^ 2 from
    fun v => (bracket_sq v).symm,← pow_mul] at h
  exact h.const_mul _

theorem product_int (hf : LogSlice f c C a A L) (hg : Field g M) : Integrable (f*g) := by
  refine ((moment_int hf.density hf.bounds (by decide : 0 < 4)).const_mul M).mono'
    (hf.continuous.mul hg.cont).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (hf.density.pos v).le,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hg.size v) (hf.density.pos v).le).trans_eq (by ring)

theorem quotient_bound (hf : LogSlice f c C a A L) (hg : Field g M)
    (hξ : ‖ξ‖ ≤ 1) (ht : t ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    ‖quotient f g ξ t v‖ ≤ allowance C a L M v := by
  let w := v + t • ξ
  let B := bell (gaussianCost C a) (a/4) v
  have ht' := ht.1
  have hb := bracket_ge_one v
  have hx := displacement hξ ht.1.le
  have hs := hx.trans ht.2
  have hh := gaussian_near hf hs v
  have hn : 0 < f w := hf.density.pos w
  have hw : f w ≤ B := (le_mul_of_one_le_right hn.le (one_le_pow₀ hb)).trans hh
  have hv : |f w-f v| ≤ 2*L * B * t := by
    refine (le_mul_of_one_le_right (abs_nonneg _) hb).trans ?_
    exact first_increment hf hξ ht v
  have hp : 0 ≤ B := hn.le.trans hw
  have hm := hg.nonneg
  have hl := hf.logControl.nonneg
  have hi : |g w-g v| ≤ M * bracket v ^ 4 * t :=
    (hg.step v _ hs).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [quotient,Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos ht',inv_mul_le_iff₀ ht']
  change |f w*g w-f v*g v| ≤ t * (M * (1+2*L) * (bracket v ^ 4 * B))
  rw [show f w*g w-f v*g v = f w*(g w-g v) + (f w-f v)*g v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hn]
  exact (add_le_add (mul_le_mul hw hi (abs_nonneg _) hp)
    (mul_le_mul hv (hg.size v) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem quotient_limit (hf : LogSlice f c C a A L) (hd : DifferentiableAt ℝ g v)
    (ξ : Velocity) :
    Tendsto (fun t => quotient f g ξ t v) (𝓝[>] 0) (𝓝 (flux f g ξ v)) := by
  have he : DifferentiableAt ℝ (f*g) v :=
    ((Appendix.slice_c1 hf).differentiable le_rfl v).mul hd
  exact (he.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero_right

theorem flux_identity (hf : LogSlice f c C a A L) (hg : Field g M)
    (hd : ∀ᵐ v ∂volume, DifferentiableAt ℝ g v) (hξ : ‖ξ‖ ≤ 1) :
    Integrable (flux f g ξ) ∧ (∫ v, flux f g ξ v) = 0 := by
  have hi := allowance_int hf.bounds.decay C L M
  have hb := (Ioc_mem_nhdsGT zero_lt_one : Ioc (0:ℝ) 1 ∈ 𝓝[>] 0)
  constructor
  · refine hi.mono' (Measurable.aestronglyMeasurable ?_) (hd.mono fun v hv =>
      le_of_tendsto (quotient_limit hf hv ξ).norm (Eventually.mono hb fun _ ht =>
        quotient_bound hf hg hξ ht v))
    exact (show Continuous (fun G : Velocity →L[ℝ] ℝ => G ξ) by fun_prop).measurable.comp
      (measurable_fderiv ℝ (f*g))
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := quotient f g ξ) (f := flux f g ξ) (l := 𝓝[>] (0:ℝ)) _ (Eventually.of_forall
      fun t => (show Continuous (quotient f g ξ t) by
        have hc : Continuous (f*g) := hf.continuous.mul hg.cont
        unfold quotient
        fun_prop).aestronglyMeasurable) (Eventually.mono hb fun t ht =>
          ae_of_all _ (quotient_bound hf hg hξ ht)) hi
      (hd.mono fun _ hv => quotient_limit hf hv ξ)
  have hz (t : ℝ) : (∫ v, quotient f g ξ t v) = 0 := by
    have hj := product_int hf hg
    unfold quotient
    rw [integral_const_mul,integral_sub (hj.comp_add_right _) hj,integral_add_right_eq_self,
      sub_self,mul_zero]
  simp_rw [hz] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem flux_eq (hf : LogSlice f c C a A L) (hd : DifferentiableAt ℝ g v) (ξ : Velocity) :
    flux f g ξ v = f v * (fderiv ℝ (logDensity f) v ξ * g v + fderiv ℝ g v ξ) := by
  rw [flux,fderiv_mul ((Appendix.slice_c1 hf).differentiable le_rfl v) hd,
    density_derivative hf.density.pos hf.logControl.diff]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

end Fisher.Clipped
end FengWangKac.Boltzmann
