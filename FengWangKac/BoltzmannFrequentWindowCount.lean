import FengWangKac.BoltzmannFrequentWindowCommon

/-! # Counting a positive fraction of all dyadic indices -/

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
variable {g₂ : ℕ → ℕ} {m₂ : ℕ}

open scoped Classical

def indices (P : ℕ → Prop) (n : ℕ) := (Finset.range (n+1)).filter P

theorem counting {P : ℕ → Prop} (hm : 0 < m₂) (hg : StrictMono g₂)
    (h : ∀ᶠ i in atTop, g₂ i ≤ m₂*i ∧ P (g₂ i)) :
    ∀ᶠ n : ℕ in atTop, n < 2*m₂*(indices P n).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2*N*m₂)] with n hn
  have he := (Nat.le_div_iff_mul_le hm).mpr hn
  have hi : (Finset.Icc N (n/m₂)).image g₂ ⊆ indices P n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
    have hv := ((hN i hi).1.trans (Nat.mul_le_mul_left m₂ hi')).trans (Nat.mul_div_le n m₂)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hv),(hN i hi).2⟩
  have hc := Finset.card_le_card hi
  rw [Finset.card_image_of_injective _ hg.injective,Nat.card_Icc] at hc
  have hx : n/m₂+1 ≤ 2*(indices P n).card := by omega
  refine (Nat.lt_mul_div_succ n hm).trans_le ?_
  exact (Nat.mul_le_mul_left m₂ hx).trans_eq (by ring)

theorem bounded {P : ℕ → Prop} (h : ∀ᶠ i in atTop, ¬ P i) :
    ∀ᶠ n : ℕ in atTop, 2*m₂*(indices P n).card ≤ n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2*m₂*N)] with n hn
  have hi : indices P n ⊆ Finset.range N := by
    intro j hj
    exact Finset.mem_range.mpr (lt_of_not_ge fun he => hN j he (Finset.mem_filter.mp hj).2)
  have hc := Finset.card_le_card hi
  rw [Finset.card_range] at hc
  exact (Nat.mul_le_mul_left _ hc).trans hn

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
