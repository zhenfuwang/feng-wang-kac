import FengWangKac.BoltzmannWindowMassGlobal
import FengWangKac.BoltzmannCriticalWindowSparse

/-! # A common upper bound for excess growth against a clipped potential -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Accumulated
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
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}
open WindowMass LocalMass.Interior LocalMass.Kato
variable {F₁ Z₂ : ℝ → ℝ} {e W₂ D₂ X₁ H₃ ζ₀ : ℝ}

theorem flux_bound (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hM : 0 < M) (hX : 0 < X) (hK : 0 < K) (hc : CappedLoss.Bound (u t) γ M K)
    (hh : tail (M/2) (u t) ≤ X*(M/2)^(1-Q))
    : applyGate M (u t) (flux b γ (u t)) ≤
      (16*b.betaTwo*(2^Q+1))*K*(X*M^(1-Q)) := by
  have hf := hl.density _ ht
  have hj := load_bound hf γ (CappedLoss.incoming hf hK.le hc hM)
  have hz := Superlevel.pay hf S.soft S.base.folded hM (hl.difference_integrable ht) hj.integrable
  have ha := mul_le_mul_of_nonneg_left hj.le hM.le
  rw [← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul] at ha
  have he := (tail_mono hf (half_pos hM) (half_le_self hM.le)).trans
    (hh.trans_eq (CriticalTail.previous hM X Q))
  have hu := ha.trans (mul_le_mul_of_nonneg_left
    (add_le_add (size_bound hf hM hh) he) hK.le)
  have hp := b.second_pos
  have hd := (integral_nonneg (leak_nn hf M) (μ := (full b γ).law)).trans hz.le
  unfold Superlevel.amount at hd
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*b.betaTwo),hd,
    show 0 ≤ b.betaTwo*K*2^Q*(X*M^(1-Q)) by positivity,
    show 0 ≤ b.betaTwo*K*(X*M^(1-Q)) by positivity]

end Accumulated
end FengWangKac.Boltzmann.Continuation.Viscosity
