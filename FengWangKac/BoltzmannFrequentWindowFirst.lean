import FengWangKac.BoltzmannMixedWindowGlobal
import FengWangKac.BoltzmannCriticalWindowRange
import FengWangKac.BoltzmannCriticalWindowRemote

/-! # Choose a first failed stage with control of every lower level -/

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
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}

def First (u : ℝ → Velocity → ℝ) (γ Q X K T H M : ℝ) :=
  Miss u γ Q X K T (H/X^(index γ)) M ∧
  ∀ L ∈ Ioc (0:ℝ) (M/2), Stage u γ Q X K T (H/X^(index γ)) L

theorem select (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hs : ¬ LocallyBounded u T)
    (hq : 3 ≤ Q) (hQ : 3 < Q*(3+γ+ν₀)) (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (hU : 1 ≤ U) (hX : 1 ≤ X) (hH : 0 < H)
    (hh : ∀ t ≥ 0, ∀ M ∈ Ioc (0:ℝ) U, tail M (u t) ≤ X*M^(1-Q)) :
    ∃ M ≥ U, First u γ Q X K T H M := by
  classical
  let D := H/X^(index γ)
  have hx := one_pos.trans_le hX
  have hd : 0 < D := by unfold D; positivity
  let bad := fun i : ℕ => ∃ M ∈ Ioc (0:ℝ) (2^i), ¬ Stage u γ Q X K T D M
  have he : ∃ i, bad i := by
    obtain ⟨M,hM,_,t,ht',hr,hm⟩ := LossWindow.first hl hb hc ht hs hq hQ ha hk hU hX hd hh
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
    exact ⟨i,M,⟨lt_of_lt_of_le (by positivity) (hU.trans hM),hi.le⟩,
      fun h => hm.not_ge (h t ht' hr).1⟩
  obtain ⟨M,⟨hM,hm⟩,hf⟩ := Nat.find_spec he
  have hj : Nat.find he ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hm
    apply hf
    intro t ht' _
    exact ⟨hh t ht'.1 M ⟨hM,hm.trans hU⟩,hk.small S.soft hq
      (hl.density _ ht'.1) (inverse_of_limit hl ht'.1) hX hM hm⟩
  have hg : ∀ L ∈ Ioc (0:ℝ) (M/2), Stage u γ Q X K T D L := by
    intro L hL
    by_contra ho
    apply Nat.find_min he (show Nat.find he-1 < Nat.find he by omega)
    refine ⟨L,⟨hL.1,hL.2.trans ((div_le_iff₀ zero_lt_two).mpr ?_)⟩,ho⟩
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    exact hm
  have h₀ := hg _ (right_mem_Ioc.mpr (half_pos hM))
  have hb' : ∃ t ∈ Ico (0:ℝ) T, edge T γ Q D M ≤ t ∧ X*M^(1-Q) < tail M (u t) := by
    by_contra! hn
    apply hf
    intro t hy hτ
    exact ⟨hn t hy hτ,upgrade hl hk hX hM h₀ hy ((edge_gap hM hd ha T).le.trans hτ)⟩
  refine ⟨M,?_,⟨h₀,hb'⟩,hg⟩
  obtain ⟨t,hy,_,hf⟩ := hb'
  exact le_of_not_gt fun h => hf.not_ge (hh t hy.1 M ⟨hM,h.le⟩)

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
