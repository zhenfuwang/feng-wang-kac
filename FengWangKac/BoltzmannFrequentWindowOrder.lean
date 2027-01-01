import FengWangKac.BoltzmannFrequentWindowFirst

/-! # Monotonicity up to a factor two for the first density level -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace FrequentWindow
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
open Partial hiding frequency
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}

theorem monotone (hγ : VerySoft γ) (hH : 0 < H) (hx : 0 < X)
    (hn : 0 < M₁) (hh : X ≤ X₁)
    (h : First u γ Q X K T H M) (h' : First u γ Q X₁ K T H M₁) :
    M/2 < M₁ := by
  by_contra! hs
  obtain ⟨_,t,ht,hg,hf⟩ := h'.1
  have hi := h.2 M₁ ⟨hn,hs⟩
  have hy := (index_mem hγ).1
  have he : edge T γ Q (H/X^(index γ)) M₁ ≤ edge T γ Q (H/X₁^(index γ)) M₁ := by
    unfold edge
    gcongr
  exact hf.not_ge (((hi t ht (he.trans hg)).1).trans
    (mul_le_mul_of_nonneg_right hh (by positivity)))

def size (G₀ W₀ Q : ℝ) (i : ℕ) := G₀*(W₀^i)^(Q-3)

theorem next_size (G₀ : ℝ) (hW : 0 < W₀) (Q : ℝ) (i : ℕ) :
    size G₀ W₀ Q (i+1) = size G₀ W₀ Q i*W₀^(Q-3) := by
  rw [size,size,pow_succ,Real.mul_rpow (by positivity) hW.le,mul_assoc]

theorem step (hγ : VerySoft γ) (hH : 0 < H) (hG : 0 < G₀) (hW : 1 < W₀)
    (hq : 3 < Q) (ha : 0 < BalanceTail.exponent γ Q)
    (hw : D*2^(BalanceTail.exponent γ Q) ≤ W₀^((Q-3)*index γ))
    (hD : 0 < D) (hm : 0 < M) (hn : 0 < M₁)
    (h : First u γ Q (size G₀ W₀ Q i) K T H M)
    (h' : First u γ Q (size G₀ W₀ Q (i+1)) K T H M₁) :
    D*frequency γ Q (size G₀ W₀ Q i) M ≤ frequency γ Q (size G₀ W₀ Q (i+1)) M₁ := by
  let X := size G₀ W₀ Q i
  have hW' := one_pos.trans hW
  have hx : 0 < X := by unfold X size; positivity
  have he := next_size G₀ hW' Q i
  have hy : X ≤ size G₀ W₀ Q (i+1) := by
    rw [he]
    exact le_mul_of_one_le_right hx.le (Real.one_le_rpow hW.le (sub_nonneg.mpr hq.le))
  have hs := monotone hγ hH hx hn hy h h'
  have hm' : M ≤ 2*M₁ := by linarith only [hs]
  rw [LossWindow.frequency,LossWindow.frequency,he,Real.mul_rpow hx.le (by positivity),← Real.rpow_mul hW'.le]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hm' ha.le) (by positivity)) hD.le) ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn.le]
  unfold X at hx
  linarith only [mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ (size G₀ W₀ Q i)^(index γ)*M₁^(BalanceTail.exponent γ Q))]

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
