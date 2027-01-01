import FengWangKac.BoltzmannCappedLossDyadic
import FengWangKac.BoltzmannRadialTracePersistence

/-! # Three-region estimate for the clipped kinetic potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LeftPeak
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}

theorem exterior (hA : 0 < A) (he : γ+2 = -A) (hR : 0 < R)
    (hw : R ≤ ‖w‖) : ‖w‖^γ ≤ R^(-A)*inverse w := by
  have hp := hR.trans_le hw
  rw [inverse,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    ← Real.rpow_natCast,← Real.rpow_add hp]
  norm_num
  rw [he]
  exact Real.rpow_le_rpow_of_nonpos hR hw (neg_nonpos.mpr hA.le)

theorem three_regions (hf : Density f) (hγ : VerySoft γ) (hA : 0 < A)
    (he : γ+2 = -A) (hM : 0 < M) (ha : 0 < a) (hR : 0 < R) (hi : InverseBound f I)
    (hp : ∀ x, Morrey.mass x R f ≤ K) :
    CappedLoss.Bound f γ M (M*a^γ*(a^3*Morrey.price γ)+a^γ*K+R^(-A)*I) := by
  intro x
  have hm := hf.measurable
  have hx := expectedReflection ((Morrey.scaled_price hγ ha).scale
    (by positivity : 0 ≤ M*a^γ)) x
  have hm' : Expected volume (Morrey.localPart x R f) K :=
    ⟨hf.integrable.indicator measurableSet_closedBall,hp x⟩
  have hz := hm'.scale (by positivity : 0 ≤ a^γ)
  have hw := (hi x).scale (by positivity : 0 ≤ R^(-A))
  refine ((hx.add hz).add hw).mono (by fun_prop) (fun v =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (le_min (hf.nonneg _) hM.le)) ?_
  intro v
  have hv := hf.nonneg v
  have h₀ := mul_nonneg (show 0 ≤ M*a^γ by positivity) (localPower_nonneg γ (a⁻¹ • (x-v)))
  have h₁ := mul_nonneg (show 0 ≤ a^γ by positivity)
    (show 0 ≤ Morrey.localPart x R f v from indicator_nonneg (fun w _ => hf.nonneg w) v)
  have h₂ := mul_nonneg (show 0 ≤ R^(-A) by positivity) (mul_nonneg (inverse_nn (v-x)) hv)
  by_cases hd : ‖x-v‖ < a
  · rw [norm_sub_rev v]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (Morrey.local_loss ha (min_le_right _ _) hd γ) h₁) h₂
  have hu := le_of_not_gt hd
  rw [norm_sub_rev] at hu
  have hq := mul_le_mul_of_nonneg_left (min_le_left (f v) M) (Real.rpow_nonneg (norm_nonneg (v-x)) γ)
  by_cases hs : v ∈ closedBall x R
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le h₀ ?_) h₂
    rw [Morrey.localPart,indicator_of_mem hs]
    exact hq.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ha hu (by linarith only [hγ.2])) hv)
  rw [mem_closedBall,dist_eq_norm] at hs
  refine le_add_of_nonneg_of_le (add_nonneg h₀ h₁) (hq.trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exterior hA he hR (le_of_not_ge hs)) hv

end LeftPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
