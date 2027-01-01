import FengWangKac.BoltzmannFrequentWindowGrowth

/-! # A strictly increasing sequence of dyadic windows at each singular time -/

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

structure Grid (u : ℝ → Velocity → ℝ) (γ Q G₀ W₀ K T H : ℝ)
    (F₂ : ℕ → ℝ) (g₂ : ℕ → ℕ) : Prop where
  starts : ∀ i, W₀^i ≤ F₂ i
  sizes : ∀ i, 1 ≤ size G₀ W₀ Q i
  fails : ∀ i, First u γ Q (size G₀ W₀ Q i) K T H (F₂ i)
  strict : StrictMono g₂
  bounds : ∀ i, (2:ℝ)^(g₂ i) ≤ frequency γ Q (size G₀ W₀ Q i) (F₂ i) ∧
    frequency γ Q (size G₀ W₀ Q i) (F₂ i) < 2*(2:ℝ)^(g₂ i)

theorem grid (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hq : 3 < Q) (hQ : 3 < Q*(3+γ+ν₀)) (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (hW : 1 < W₀) (hG : 1 ≤ G₀)
    (hw : 2*2^(BalanceTail.exponent γ Q) ≤ W₀^((Q-3)*index γ))
    (hh : ∀ U ≥ (1:ℝ), 1 ≤ G₀*U^(Q-3) ∧
      ∀ t ≥ 0, ∀ M ∈ Ioc (0:ℝ) U, tail M (u t) ≤ G₀*U^(Q-3)*M^(1-Q)) (hH : 0 < H) :
    ∃ F₂ g₂, Grid u γ Q G₀ W₀ K T H F₂ g₂ := by
  have h₁ (i : ℕ) : 1 ≤ W₀^i := one_le_pow₀ hW.le
  have hx (i : ℕ) : 1 ≤ size G₀ W₀ Q i := (hh _ (h₁ i)).1
  choose F₂ hs' hf using fun i => select hl hb hc ht hs hq.le hQ ha hk (h₁ i)
    (hx i) hH (hh _ (h₁ i)).2
  have hm (i) : 1 ≤ F₂ i := (h₁ i).trans (hs' i)
  let Z := fun i => frequency γ Q (size G₀ W₀ Q i) (F₂ i)
  have hz (i) : 1 ≤ Z i := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (hx i) (index_mem S.soft).1.le) (Real.one_le_rpow (hm i) ha.le)
  have he (i) : 2*Z i ≤ Z (i+1) :=
    step S.soft hH (one_pos.trans_le hG) hW hq ha hw zero_lt_two
      (one_pos.trans_le (hm i)) (one_pos.trans_le (hm _)) (hf i) (hf (i+1))
  obtain ⟨g₂,hg,h⟩ := dyadic hz he
  exact ⟨F₂,g₂,hs',hx,hf,hg,h⟩

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
