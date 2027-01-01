import FengWangKac.BoltzmannLeftPeakAmplification
import FengWangKac.BoltzmannIntegralLossSmoothing

/-! # Raising the cutoff in a singular potential by one dyadic level -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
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
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}

theorem increment (hf : Density f) (hγ : VerySoft γ) (hM : 0 < M) (ha : 0 < a)
    (hh : CappedLoss.Bound f γ (2*M) K) (he : tail (2*M) f ≤ 2*X) :
    CappedLoss.Bound f γ (2*(2*M))
      (K+(2*M*a^γ*(a^3*Morrey.price γ)+a^γ*(2*X))) := by
  intro x
  have hm := hf.measurable
  have hx := expectedReflection ((Morrey.scaled_price hγ ha).scale
    (by positivity : 0 ≤ 2*M*a^γ)) x
  have hz : Expected volume (Superlevel.excess (2*M) f) (2*X) :=
    ⟨excess_int hf (by positivity),he⟩
  refine ((hh x).add (hx.add (hz.scale (by positivity : 0 ≤ a^γ)))).mono (by fun_prop)
    (fun v => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (le_min (hf.nonneg _) (by positivity))) ?_
  intro v
  have hv := hf.nonneg v
  have h₀ := mul_nonneg (show 0 ≤ 2*M*a^γ by positivity)
    (localPower_nonneg γ (a⁻¹ • (x-v)))
  have h₁ := mul_nonneg (show 0 ≤ a^γ by positivity) (excess_nn (2*M) f v)
  rw [← sub_le_iff_le_add',← mul_sub]
  let z := min (f v) (2*(2*M)) - min (f v) (2*M)
  by_cases hd : ‖x-v‖ < a
  · rw [norm_sub_rev v]
    have hu : z ≤ 2*M := by
      unfold z
      rcases le_total (f v) (2*M) with h|h
      · rw [min_eq_left h]
        linarith only [min_le_left (f v) (2*(2*M)),hM]
      rw [min_eq_right h]
      linarith only [min_le_right (f v) (2*(2*M))]
    exact le_add_of_le_of_nonneg (Morrey.local_loss ha hu hd γ) h₁
  have hu := le_of_not_gt hd
  rw [norm_sub_rev] at hu
  have hz' : z ≤ Superlevel.excess (2*M) f v := by
    unfold z Superlevel.excess
    rcases le_total (f v) (2*M) with h|h
    · rw [min_eq_left h]
      exact (sub_nonpos.mpr (min_le_left _ _)).trans (le_max_right _ _)
    rw [min_eq_right h]
    exact (sub_le_sub_right (min_le_left _ _) _).trans (le_max_left _ _)
  exact le_add_of_nonneg_of_le h₀ ((mul_le_mul_of_nonneg_left hz'
    (Real.rpow_nonneg (norm_nonneg _) _)).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ha hu (by linarith only [hγ.2])) (excess_nn _ _ _)))

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity
