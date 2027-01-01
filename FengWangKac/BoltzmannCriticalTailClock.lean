import FengWangKac.BoltzmannCriticalTailPayment

/-! # Nested backward intervals matched to the clipped loss exponent -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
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
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}

open HighTail (index index_mem)

def lagFactor (b : Angular) (γ Q K : ℝ) := 2^Q/(b.betaTwo*K*(2^(BalanceTail.exponent γ Q)-1))
def edge (T γ Q H M : ℝ) := T-H/M^(BalanceTail.exponent γ Q)

theorem lagFactor_pos (b : Angular) (he : 0 < BalanceTail.exponent γ Q) (hK : 0 < K) :
    0 < lagFactor b γ Q K := by
  have hp := b.second_pos
  have hi := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) he)
  unfold lagFactor
  positivity

theorem edge_sub (hM : 0 < M) (T γ Q H : ℝ) :
    edge T γ Q H M - edge T γ Q H (M/2) = H*(2^(BalanceTail.exponent γ Q)-1)/M^(BalanceTail.exponent γ Q) := by
  rw [edge,edge,Real.div_rpow hM.le (by norm_num)]
  field_simp
  ring

theorem edge_gap (hM : 0 < M) (hH : 0 < H) (he : 0 < BalanceTail.exponent γ Q) (T : ℝ) :
    edge T γ Q H (M/2) < edge T γ Q H M := by
  rw [← sub_pos,edge_sub hM]
  have hi := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) he)
  positivity

theorem lag (he : 0 < BalanceTail.exponent γ Q) (hK : 0 < K) (hM : 0 < M)
    (hX : 1 ≤ X) (hγ : VerySoft γ) (hH : H = lagFactor b γ Q K)
    (ht : edge T γ Q H M ≤ t) :
    X*(M/2)^(1-Q) ≤
      b.betaTwo*BalanceTail.rate γ Q K X M*(X*M^(1-Q))*(t-edge T γ Q H (M/2)) := by
  have hx := one_pos.trans_le hX
  have hb := b.second_pos
  have hp := BalanceTail.rate_pos γ Q hK hx hM
  have hi := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _)
    (show 0 ≤ b.betaTwo*BalanceTail.rate γ Q K X M*(X*M^(1-Q)) by positivity))
  rw [edge_sub hM,hH,lagFactor,BalanceTail.rate,previous hM]
  have ha := Real.one_le_rpow hX (index_mem hγ).1.le
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (2:ℝ)^Q/2 ≤ 2^Q*X^(index γ) from
      (half_le_self (by positivity)).trans (le_mul_of_one_le_right (by positivity) ha))
      (show 0 ≤ X*M^(1-Q) by positivity)) ?_
  exact le_of_eq (by field_simp)

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
