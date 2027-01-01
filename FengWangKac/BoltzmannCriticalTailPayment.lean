import FengWangKac.BoltzmannCriticalTailDrop

/-! # Forcing strict descent at and above a critical concentration threshold -/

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

theorem previous (hM : 0 < M) (X Q : ℝ) :
    X*(M/2)^(1-Q) = (2:ℝ)^Q/2*(X*M^(1-Q)) := by
  rw [Real.div_rpow hM.le (by norm_num),Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  field_simp

theorem pay (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hM : 0 < M) (hX : 0 < X) (hK : 0 < K) (hc : CappedLoss.Bound (u t) γ M K)
    (hh : tail (M/2) (u t) ≤ X*(M/2)^(1-Q))
    (hv : -(b.betaTwo*K*(X*M^(1-Q))) ≤ applyGate M (u t) (flux b γ (u t))) :
    Expected (full b γ).law (leak M (u t))
      (4*b.betaTwo*(4*K)*(2^Q+1)*(X*M^(1-Q))) := by
  have hf := hl.density _ ht
  have hj := load_bound hf γ (CappedLoss.incoming hf hK.le hc hM)
  have hz := Superlevel.pay hf S.soft S.base.folded hM (hl.difference_integrable ht) hj.integrable
  have ha := mul_le_mul_of_nonneg_left hj.le hM.le
  rw [← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul] at ha
  have he := (tail_mono hf (half_pos hM) (half_le_self hM.le)).trans
    (hh.trans_eq (previous hM X Q))
  have hu := ha.trans (mul_le_mul_of_nonneg_left
    (add_le_add (size_bound hf hM hh) he) hK.le)
  have hp := b.second_pos
  refine hz.trans ?_
  unfold Superlevel.amount
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*b.betaTwo),hv,
    show 0 ≤ b.betaTwo*K*2^Q*(X*M^(1-Q)) by positivity,
    show 0 ≤ b.betaTwo*K*(X*M^(1-Q)) by positivity]

theorem prevents (h : Drop (u t) b ν₀ l R (4*K) Q X M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (ht : 0 ≤ t)
    (hM : 0 < M) (hX : 0 < X) (hK : 0 < K)
    (ha : Ready (u t) γ R) (hc : CappedLoss.Bound (u t) γ M K)
    (hh : tail (M/2) (u t) ≤ X*(M/2)^(1-Q)) (he : X*M^(1-Q) ≤ tail M (u t)) :
    applyGate M (u t) (flux b γ (u t)) < -(b.betaTwo*K*(X*M^(1-Q))) := by
  by_contra! hv
  obtain ⟨r,hr,U,hU,hr',hs,hw,hd⟩ := h
  have hp := pay hl ht hM hX hK hc hh hv
  have hR := ha.radius
  have hs' := (mul_le_mul_of_nonneg_left (size_estimate ha.density hM hh)
    (by positivity : 0 ≤ 256*R)).trans hs
  have hz : 0 < X*M^(1-Q) := by positivity
  have hf := ha.band_lower hb hM hr hr' hs' hU hw hp (half_pos hz)
    ((add_halves _).le.trans he)
  exact (mul_lt_mul_of_pos_right hd hz).not_ge (by linarith only [hf])

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
