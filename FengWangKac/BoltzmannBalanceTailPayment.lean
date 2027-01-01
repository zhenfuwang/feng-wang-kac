import FengWangKac.BoltzmannBalanceTailLow

/-! # Charging the escaping mass with a clipped potential at the same height -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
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

theorem size_bound (hf : Density f) (hM : 0 < M)
    (h : tail (M/2) f ≤ X*(M/2)^(1-P)) :
    M*Superlevel.size M f ≤ 2^P*(X*M^(1-P)) := by
  have hh := (lag hf (half_pos hM) (half_lt_self hM)).trans h
  have he := halved hM X P
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_eq_iff (by positivity : (2:ℝ)^P ≠ 0)] at he
  linarith only [hh,he]

theorem size_estimate (hf : Density f) (hM : 0 < M)
    (h : tail (M/2) f ≤ X*(M/2)^(1-P)) :
    Superlevel.size M f ≤ 2^P*X*M^(-P) := by
  apply le_of_mul_le_mul_left _ hM
  refine (size_bound hf hM h).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add hM,Real.rpow_one]
  ring

theorem pay (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hM : 0 < M) (hK : 0 < K) (hc : CappedLoss.Bound (u t) γ M K)
    (hh : tail (M/2) (u t) ≤ X*(M/2)^(1-P)) (he : tail M (u t) = X*M^(1-P))
    (hv : 0 ≤ applyGate M (u t) (flux b γ (u t))) :
    Expected (full b γ).law (leak M (u t))
      (4*b.betaTwo*K*(2^P+1)*(X*M^(1-P))) := by
  have hf := hl.density _ ht
  have hj := load_bound hf γ (CappedLoss.incoming hf hK.le hc hM)
  have hz := Superlevel.pay hf S.soft S.base.folded hM (hl.difference_integrable ht) hj.integrable
  have ha := mul_le_mul_of_nonneg_left hj.le hM.le
  rw [← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul,he] at ha
  have hu := ha.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (size_bound hf hM hh) _) hK.le)
  have hp := b.second_pos
  refine hz.trans ?_
  unfold Superlevel.amount
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*b.betaTwo),hv]

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
