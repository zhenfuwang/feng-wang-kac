import FengWangKac.BoltzmannMixedWindowDuration

/-! # A fixed fraction of times with large exterior excess -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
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
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

theorem outer_le (hf : Density f) (hM : 0 < M) (V₀ : ℝ) :
    CriticalTail.remainder M V₀ f ≤ tail M f := by
  exact integral_mono (outer_int hf hM V₀) (excess_int hf hM.le)
    (fun v => indicator_le_self' (fun _ _ => excess_nn _ _ _) v)

def densityFactor (b : Angular) (γ Q K : ℝ) :=
  (4*CriticalWindow.price b K Q*span b γ Q K)⁻¹

def timeFactor (b : Angular) (Q K : ℝ) :=
  (4*CriticalWindow.price b K Q*(2^Q/2))⁻¹

theorem factors (b : Angular) (ha : 0 < BalanceTail.exponent γ Q) (hk : 0 < K) :
    0 < densityFactor b γ Q K ∧ 0 < timeFactor b Q K := by
  have := span_pos b ha hk
  have := CriticalWindow.price_pos b hk Q
  unfold densityFactor timeFactor
  constructor <;> positivity

theorem fraction (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : ∀ y ≥ 0, Ready (u y) γ R)
    (ha : 0 < BalanceTail.exponent γ Q) (hk : Prices γ Q (Fisher.information f) K)
    (h : Choice b ν₀ l R (8*K) P Q L δ)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hX : 1 ≤ X) (hM : 1 ≤ M)
    (hz : z = X*M^(P-Q)) (hB : B = frequency γ Q X M)
    (hs : s = T-span b γ Q K/B) (hs₀ : 0 ≤ s)
    (hm : Miss u γ Q X K T (lagFactor b γ Q K/X^(index γ)) M) :
    timeFactor b Q K < B*volume.real
      (activeTimes (CriticalWindow.exterior u M (CriticalWindow.speed δ z P)) s T
        (densityFactor b γ Q K * (X*M^(1-Q)))) := by
  have h₀ := one_pos.trans_le hM
  have hx := one_pos.trans_le hX
  have hp := span_pos b ha hk.positive
  have hB' : 0 < B := hB.symm ▸ frequency_pos hx h₀ _ _
  have hg : s ≤ T := hs.le.trans (sub_le_self _ (by positivity))
  have hh := integral_lower hl hb hr ha hk h hP he hX hM hz hB hs hs₀ hm
  rw [show CriticalWindow.price b (K*B) Q = CriticalWindow.price b K Q*B by
    unfold CriticalWindow.price
    ring] at hh
  refine duration (CriticalWindow.continuous hl h₀ _) hg (by positivity) hB'
    (by positivity) (CriticalWindow.price_pos b hk.positive Q) hp
    (by rw [hs,sub_sub_cancel]) ?_ hh
  intro t ht
  have ht' := hs₀.trans ht.1.le
  have hw := previous_edge hx h₀ γ Q T (lagFactor b γ Q K)
  rw [← hB,← span,← hs] at hw
  have hv := hm.1 t ⟨ht',ht.2⟩ (hw.le.trans ht.1.le)
  rw [CriticalWindow.exterior,max_eq_right ht',← previous h₀]
  exact (outer_le (hl.density _ ht') h₀ _).trans
    ((tail_mono (hl.density _ ht') (half_pos h₀) (half_le_self h₀.le)).trans hv.1)

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
