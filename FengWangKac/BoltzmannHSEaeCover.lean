import FengWangKac.BoltzmannHSEaeProbe
import FengWangKac.BoltzmannOutwardBall

/-! # Comparison of larger balls with a single scale of translated probes -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

theorem cone_int (hr : 0 < r) (v x : Velocity) (R : ℝ) :
    IntegrableOn (fun y => cone r (v-y)) (closedBall x R) := by
  have hm : Continuous (fun y => cone r (v-y)) := (probe_cone hr).cont.comp (by fun_prop)
  exact hm.continuousOn.integrableOn_compact (isCompact_closedBall x R)

theorem inner_volume (hr : 0 < r) (hL : 1 ≤ L) (hv : v ∈ closedBall x (L*r)) :
    (π * 4 / 3) * (r/2)^3 * (1/2) ≤
      ∫ y in closedBall x (2*L*r), cone r (v-y) := by
  have hs : closedBall v (r/2) ⊆ closedBall x (2*L*r) := by
    intro y hy
    rw [mem_closedBall] at hv hy ⊢
    linarith only [dist_triangle y v x,hv,hy,hr,le_mul_of_one_le_left hr.le hL]
  have he := setIntegral_mono_set (cone_int hr v x (2*L*r))
    (ae_of_all _ fun y => (cone_mem hr (v-y)).1) (ae_of_all _ fun _ h => hs h)
  rw [← volume_velocity_ball v (by positivity : 0 ≤ r/2),← smul_eq_mul,
    ← setIntegral_const]
  exact (setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
    (cone_int hr v v (r/2)) measurableSet_closedBall fun y hy => cone_lower hr
    (by rw [mem_closedBall,dist_comm,dist_eq_norm] at hy; linarith)).trans he

theorem cone_prod (hf : Density f) (hr : 0 < r) (x : Velocity) (R : ℝ) :
    Integrable (fun p : Pair => cone r (p.1-p.2)*f p.1)
      (volume.prod (volume.restrict (closedBall x R))) := by
  have hc : IntegrableOn (fun _ => (1:ℝ)) (closedBall x R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hm := hf.measurable
  have hh := (probe_cone hr).cont
  refine (hf.integrable.mul_prod hc).mono'
    (((hh.measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_fst)).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (mul_nonneg (cone_mem hr _).1 (hf.nonneg _)),mul_one]
  exact mul_le_of_le_one_left (hf.nonneg _) (cone_mem hr _).2

theorem cover_integral (hf : Density f) (hr : 0 < r) (hL : 1 ≤ L) (x : Velocity) :
    ((π * 4 / 3) * (r/2)^3 * (1/2)) * (∫ v in closedBall x (L*r), f v) ≤
      ∫ y in closedBall x (2*L*r), sample (cone r) f y := by
  have hi := cone_prod hf hr x (2*L*r)
  unfold sample
  rw [← integral_indicator measurableSet_closedBall,← integral_const_mul,← integral_integral_swap hi]
  refine integral_mono ((hf.integrable.indicator measurableSet_closedBall).const_mul _)
    hi.integral_prod_left fun v => ?_
  dsimp only
  rw [integral_mul_const]
  by_cases hv : v ∈ closedBall x (L*r)
  · rw [indicator_of_mem hv]
    exact mul_le_mul_of_nonneg_right (inner_volume hr hL hv) (hf.nonneg _)
  rw [indicator_of_notMem hv,mul_zero]
  exact mul_nonneg (integral_nonneg fun y => (cone_mem hr (v-y)).1) (hf.nonneg _)

theorem cover (hf : Density f) (hr : 0 < r) (hL : 1 ≤ L) (hc : 0 ≤ c)
    (h : ∀ y ∈ closedBall x (2*L*r), c*sample (cone r) f y ≤ M) :
    c*(∫ v in closedBall x (L*r), f v) ≤ 128*L^3*M := by
  have hi := (cone_prod hf hr x (2*L*r)).integral_prod_right
  have ht := setIntegral_mono_on (hi.const_mul c)
    (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall h
  rw [integral_const_mul,setIntegral_const,smul_eq_mul,
    volume_velocity_ball x (by have := zero_lt_one.trans_le hL; positivity)] at ht
  have he := (mul_le_mul_of_nonneg_left (cover_integral hf hr hL x) hc).trans ht
  rw [← mul_le_mul_iff_right₀ (show 0 < (π * 4 / 3) * (r/2)^3 * (1/2) by positivity)]
  exact le_trans (le_of_eq (by ring)) (he.trans_eq (by ring))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
