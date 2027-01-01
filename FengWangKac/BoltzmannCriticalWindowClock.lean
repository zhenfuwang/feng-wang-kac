import FengWangKac.BoltzmannCriticalWindowExclusion

/-! # Arbitrarily short fixed multiples of the critical backward window -/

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

theorem exponent_eq (he : P*(3+γ+ν₀) = 3) : BalanceTail.exponent γ P = P*ν₀/3 := by
  unfold BalanceTail.exponent index
  linarith only [he]

/-- Making the allowed window shorter increases the cost in the contact test. -/
theorem select (b : Angular) (he : 0 < e) (hH : 0 < H)
    (hq : 0 < BalanceTail.exponent γ Q) (I : ℝ) :
    ∃ K, Prices γ Q I K ∧ 2^Q ≤ b.betaTwo*K*H*(2^e-1) := by
  obtain ⟨B,hb⟩ := prices γ Q I hq
  have hp := b.second_pos
  have hi := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) he)
  let K := max B (2^Q/(b.betaTwo*H*(2^e-1)))
  have hK : B ≤ K := le_max_left _ _
  refine ⟨K,⟨hb.positive.trans_le hK,hb.base.trans hK,?_⟩,?_⟩
  · have hl := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hq.le
    linarith only [hb.step,mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hl)]
  have hx : 2^Q ≤ K*(b.betaTwo*H*(2^e-1)) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  exact hx.trans_eq (by ring)

theorem lag_bound (hK : 0 < K) (hM : 0 < M) (hX : 0 < X)
    (he : e = BalanceTail.exponent γ P)
    (hH : 2^Q ≤ b.betaTwo*K*H*(2^e-1)) (ht : edge T γ P H M ≤ t)
    (hB : B = budget K γ z e M) :
    X*(M/2)^(1-Q) ≤ b.betaTwo*B*(X*M^(1-Q))*(t-edge T γ P H (M/2)) := by
  have hb := b.second_pos
  have hp : 0 < B := hB.symm ▸ budget_pos hK hM _ _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right ht _)
    (show 0 ≤ b.betaTwo*B*(X*M^(1-Q)) by positivity))
  rw [edge_sub hM,← he,hB,budget,previous hM]
  have hz := (half_le_self (by positivity : (0:ℝ) ≤ 2^Q)).trans
    ((le_mul_of_one_le_right (by positivity) (factor_one γ z)).trans
      (mul_le_mul_of_nonneg_right hH (factor_pos γ z).le))
  exact (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ X*M^(1-Q))).trans_eq
    (by field_simp)

theorem edge_eq (hM : 0 < M) (he : e = BalanceTail.exponent γ P)
    (T c : ℝ) : edge T γ P (c/2^e) (M/2) = T-c/M^e := by
  rw [edge,← he,Real.div_rpow hM.le (by norm_num)]
  field_simp

end CriticalWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
