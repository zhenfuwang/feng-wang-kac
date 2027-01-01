import FengWangKac.BoltzmannCriticalWindowNormalization

/-! # Angular escape at the exact critical time exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}

theorem fits (h : Choice b ν₀ l R K W₀ Q L δ)
    (hP : 0 < P) (hz : 0 < z) (hd : z ≤ δ) (hM : 1 ≤ M) :
    2*CriticalTail.radius L z M P ≤ π/2 := by
  have hp := one_pos.trans_le h.large
  have ha := Real.rpow_le_one_of_one_le_of_nonpos hM (show -P/3 ≤ 0 by linarith)
  unfold CriticalTail.radius
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ha)
    zero_le_two) ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hz.le hd (by norm_num : (0:ℝ) ≤ 1/3)) hp.le) zero_le_two).trans h.narrow

theorem estimate (h : Choice b ν₀ l R K W₀ Q L δ) (hM : 0 < M)
    (hz : 0 < z) (he : z = X*M^(P-Q)) :
    256*R*(2^Q*X*M^(-Q)) ≤ CriticalTail.radius L z M P ^ 3 := by
  have ha := rescale hM (show z = X*M^(P-Q) from he) 0
  rw [zero_sub,zero_sub] at ha
  rw [radius_cube hz hM]
  have ht := mul_le_mul_of_nonneg_right h.size (by positivity : 0 ≤ z*M^(-P))
  rw [ha] at ht
  rw [mul_assoc (L^3),ha]
  linarith only [ht]

theorem wins (h : Choice b ν₀ l R (8*K) W₀ Q L δ) (hγ : VerySoft γ)
    (hW : 0 < W₀) (hw : 1/W₀ = ν₀/3) (hM : 0 < M)
    (hz : 0 < z) (hu : z ≤ δ) (P : ℝ) :
    2*retention R (speed δ z W₀)*(4*b.betaTwo*(4*budget K γ z (P*ν₀/3) M)*(2^Q+1)) <
      bandCost l 1 ν₀*((CriticalTail.radius L z M P)⁻¹)^ν₀/4 := by
  have hL := one_pos.trans_le h.large
  have ha := mul_lt_mul_of_pos_right h.cost
    (by positivity : 0 < z^(-ν₀/3)*M^(P*ν₀/3))
  rw [retention,speed,min_eq_right hu,cutoff_cube h.positive hz hW,budget,
    small_factor hγ hz (hu.trans (unit h)),radius_cost hL hz hM,
    show -(1/W₀) = -ν₀/3 by rw [hw,neg_div]]
  unfold CriticalTail.active at ha
  linarith only [ha]

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
