import FengWangKac.BoltzmannSuperlevelLeak
import FengWangKac.BoltzmannDampingWeight

/-! # A fixed-angle lower bound on the probability of leaving a small set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}

theorem sine_quarter (hs : FoldAngle s) : s/4 ≤ sin (s/2) := by
  have h := mul_le_mul (tan_lower hs) hs.half_lower (by linarith [hs.1])
    (by linarith [tan_lower hs,hs.1] : 0 ≤ tan (s/2))
  rw [Real.tan_eq_sin_div_cos,div_mul_cancel₀ _ hs.half_pos.ne'] at h
  linarith

theorem kick_volume (γ : ℝ) (v : Velocity) (hs : FoldAngle s) (hf : Measurable f)
    (hi : Expected volume f B) :
    Expected (spinLaw γ) (fun x => Spread.weight γ x * f (v + kick s x))
      ((sin (s/2)^3)⁻¹ * B) := by
  have ht : 0 < sin (s/2) := by linarith [sine_quarter hs,hs.1]
  let F := fun z : Velocity => f (v+z)
  have hF : Measurable F := hf.comp (measurable_const.add measurable_id)
  have hI : Integrable F :=
    ((measurePreserving_add_left volume v).integrable_comp hf.aestronglyMeasurable).mpr hi.integrable
  obtain ⟨hx,he⟩ := Spread.compensate γ (s/2+π/2) (hF.comp (measurable_const.smul measurable_id))
    (hI.comp_smul ht.ne')
  simp_rw [kick_half]
  refine ⟨hx,he.trans_le ?_⟩
  change (∫ z, F (sin (s/2) • z)) ≤ _
  rw [Measure.integral_comp_smul_of_nonneg volume F _ (hR := ht.le),smul_eq_mul]
  simp only [Velocity,finrank_euclideanSpace_fin,F,integral_add_left_eq_self]
  exact mul_le_mul_of_nonneg_left hi.le (by positivity)

theorem small_target (hf : Density f) (hM : 0 < M) (hs : FoldAngle s)
    (hR : 0 < R) (hr : 0 < r) (hu : r ≤ s) (ht : 256*R*size M f ≤ r^3)
    (γ : ℝ) (v : Velocity) :
    Expected (spinLaw γ) (fun x => R * (Spread.weight γ x * gate M f (v + kick s x)))
      (1/4) := by
  have hi : Expected volume (gate M f) (size M f) := ⟨gate_int hf hM,le_rfl⟩
  refine ((kick_volume γ v hs (gate_meas hf.measurable M) hi).scale hR.le).trans ?_
  have hx : r/4 ≤ sin (s/2) := by linarith only [hu,sine_quarter hs]
  have ht' := pow_le_pow_left₀ (by positivity) hx 3
  have hp : 0 < sin (s/2) := by linarith
  field_simp
  linarith only [ht,ht']

theorem clip_scalar (hf : 0 ≤ y) (hx : 0 ≤ X) (hR : 0 < R)
    (hY : 0 ≤ Y) (hg : j ∈ Icc (0:ℝ) 1) (he : z ≤ R → X ≤ Y) :
    X*y ≤ Y*(y*(1-j)) + (1/R^2)*(X*(z^2*y)+X*y^3) + R*(X*j) := by
  have hn := mul_nonneg hY (mul_nonneg hf (sub_nonneg.mpr hg.2))
  have hm := mul_nonneg hR.le (mul_nonneg hx hg.1)
  have hp : 0 ≤ 1/R^2*(X*(z^2*y)+X*y^3) := by positivity
  by_cases h : z ≤ R
  · by_cases hy : y ≤ R
    · linarith only [hp,mul_le_mul_of_nonneg_right (he h) (mul_nonneg hf (sub_nonneg.mpr hg.2)),
        mul_le_mul_of_nonneg_right hy (mul_nonneg hx hg.1)]
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hn ?_) hm
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hR.le (le_of_not_ge hy) 2) (mul_nonneg hx hf),
      show 0 ≤ X*(z^2*y) by positivity]
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hn ?_) hm
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hR.le (le_of_not_ge h) 2) (mul_nonneg hx hf),show 0 ≤ X*y^3 by positivity]

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
