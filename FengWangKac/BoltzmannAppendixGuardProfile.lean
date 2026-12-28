import FengWangKac.BoltzmannAppendixGuardLog

/-! # Two derivatives of the initial quotient by the wider Gaussian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem profile_smooth (hf : ContDiff ℝ 2 f) (s : ℝ) : ContDiff ℝ 2 (profile s f) :=
  (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp.mul hf

theorem profile_log (hf : ∀ v, 0 < f v) (s : ℝ) :
    logDensity (profile s f) = fun v => s*‖v‖^2 + logDensity f v := by
  funext v
  simp only [profile,logDensity,Real.log_mul (exp_pos _).ne' (hf v).ne',Real.log_exp]

theorem profile_score (hf : Datum f C a L) (s : ℝ) :
    fderiv ℝ (logDensity (profile s f)) =
      fun v => (2*s) • innerSL ℝ v + fderiv ℝ (logDensity f) v := by
  rw [profile_log hf.density.pos]
  funext v
  refine (((Packets.norm_squared_deriv v).const_mul s).add (hf.control.diff v).hasFDerivAt).fderiv.trans ?_
  ext z
  simp
  ring

theorem profile_first (hf : Datum f C a L) (hs : 0 ≤ s) (v : Velocity) :
    ‖fderiv ℝ (logDensity (profile s f)) v‖ ≤ (2*s + L) * bracket v := by
  rw [profile_score hf]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*s),innerSL_apply_norm,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_le_bracket v) (by positivity)) (hf.first v)

theorem inner_norm : ‖(innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ one_pos.le ?_
  intro y
  rw [one_mul,innerSL_apply_norm]

theorem profile_second (hf : Datum f C a L) (hs : 0 ≤ s) (v : Velocity) :
    ‖fderiv ℝ (fderiv ℝ (logDensity (profile s f))) v‖ ≤ (2*s + L) * bracket v^2 := by
  have hd := (hf.logarithm.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl v
  have hh := (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ).hasFDerivAt (x := v)
  rw [profile_score hf,add_mul]
  change ‖fderiv ℝ ((2*s) • ⇑(innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ) +
    fderiv ℝ (logDensity f)) v‖ ≤ _
  rw [((hh.const_smul (2*s)).add hd.hasFDerivAt).fderiv]
  refine (norm_add_le ((2*s) • (innerSL ℝ : Velocity →L[ℝ] Velocity →L[ℝ] ℝ))
    (fderiv ℝ (fderiv ℝ (logDensity f)) v)).trans (add_le_add ?_ (hf.second v))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (sq_nonneg _))
    fun z => ?_
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*s),
    innerSL_apply_norm]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (bracket_ge_one _))) (norm_nonneg _)

theorem guard_profile (hf : Datum f C a L) (hs : 0 ≤ s) (ha : s < a) :
    ∃ K, Guard 2 (profile s f) K 1 1 := by
  have hd := sub_pos.mpr ha
  have hc := hf.amplitude
  have hl := hf.nonneg
  have hp := polynomialPrice_pos hd 10
  refine ⟨_,guard_of_log bracket_ge_one (profile_smooth hf.smooth s)
    (fun v => mul_pos (exp_pos _) (hf.density.pos v)) (L := 2*s+L) (by positivity)
    (K := C*polynomialPrice (a-s) 10) (by positivity)
    (fun v => ?_) (profile_first hf hs) (profile_second hf hs)⟩
  refine (mul_le_mul_of_nonneg_left
    (profile_decay hf (by linarith : s ≤ a-(a-s)) hd 10 v) (sq_nonneg _)).trans_eq ?_
  have hb := bracket_pos v
  unfold tail
  field_simp

end Regularized
end Appendix

end FengWangKac.Boltzmann
