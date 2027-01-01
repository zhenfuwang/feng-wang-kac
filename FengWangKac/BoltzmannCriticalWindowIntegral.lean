import FengWangKac.BoltzmannCriticalWindowClock

/-! # Paying for the exterior term by an integral at one velocity threshold -/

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

def limit (b : Angular) (K Q δ : ℝ) := δ/(2*price b K Q)
def test (u : ℝ → Velocity → ℝ) (s T P e W₀ A M U : ℝ) : Prop :=
  (∫ t in s..T, exterior u M U t) ≤ A*U^(-(3*W₀))*M^(1-P-e)

theorem limit_pos (b : Angular) (hK : 0 < K) (Q : ℝ) (hδ : 0 < δ) :
    0 < limit b K Q δ := by
  have := price_pos b hK Q
  unfold limit
  positivity

theorem charge (hγ : VerySoft γ) (hd : 0 < δ) (hu : δ ≤ 1) (hW : 0 < W₀)
    (hM : 0 < M) (hX : 0 < X) (hK : 0 < K)
    (hz : z = X*M^(P-Q)) (hB : B = budget K γ z e M)
    (ht : test u s T P e W₀ (limit b K Q δ) M (speed δ z W₀)) :
    price b B Q*(∫ t in s..T, exterior u M (speed δ z W₀) t) ≤ X*M^(1-Q)/2 := by
  have hp := price_pos b hK Q
  have h₀ : 0 < B := hB.symm ▸ budget_pos hK hM _ _ _
  have hz' : 0 < z := hz.symm ▸ (by positivity : 0 < X*M^(P-Q))
  have h₁ : price b B Q = price b K Q*factor γ z*M^e := by rw [hB,budget,price,price]; ring
  refine (mul_le_mul_of_nonneg_left ht (price_pos b h₀ Q).le).trans ?_
  rw [h₁,limit,show 1-P-e = (1-P)-e by ring,Real.rpow_sub hM]
  calc
    _ = factor γ z*(δ*(speed δ z W₀)^(-(3*W₀)))*M^(1-P)/2 := by field_simp
    _ ≤ z*M^(1-P)/2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (cost hγ hd hu hz' hW) (by positivity)) zero_le_two
    _ = _ := by rw [rescale hM hz]

theorem shorten (hl : S.Limit φ u) (hM : 0 < M) (ht : t ≤ T)
    (h : test u s T P e W₀ A M U) : test u s t P e W₀ A M U := by
  have hc := continuous hl hM U
  have hi : 0 ≤ ∫ y in t..T, exterior u M U y :=
    intervalIntegral.integral_nonneg ht fun y _ => nonnegative _ _ _ _
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable s t)
    (hc.intervalIntegrable t T)
  exact (le_add_of_nonneg_right hi).trans (he.le.trans h)

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
