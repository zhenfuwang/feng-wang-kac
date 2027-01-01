import FengWangKac.BoltzmannCriticalMissEdge

/-! # A first failing stage at the critical density exponent -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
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
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

theorem first (hl : S.Limit φ u) (ht : 0 < T) (hν : 0 < ν₀)
    (hs : ¬ BoundedMean u (-γ-ν₀) ν₀ T) (hq : 3 ≤ Q) (hQ : Q*(3+γ+ν₀) = 3)
    (ha : 0 < BalanceTail.exponent γ Q)
    (hk : Prices γ Q (Fisher.information f) K)
    (hU : 1 ≤ U) (hX : 1 ≤ X) (hH : 0 < H)
    (hh : ∀ t ≥ 0, ∀ M ∈ Ioc (0:ℝ) U, tail M (u t) ≤ X*M^(1-Q)) :
    ∃ M ≥ U, Miss u γ Q X K T H M := by
  by_contra! h
  have h₁ (i : ℕ) : ∀ M > (0:ℝ), M ≤ 2^i → Stage u γ Q X K T H M := by
    induction i with
    | zero =>
      intro M hM hm t ht _
      rw [pow_zero] at hm
      exact ⟨hh t ht.1 M ⟨hM,hm.trans hU⟩,hk.small S.soft hq
        (hl.density t ht.1) (inverse_of_limit hl ht.1) hX hM hm⟩
    | succ i ih =>
      intro M hM hm t ht he
      rw [pow_succ] at hm
      have h₀ := ih _ (half_pos hM) ((div_le_iff₀ zero_lt_two).mpr hm)
      refine ⟨?_,upgrade hl hk hX hM h₀ ht ((edge_gap hM hH ha T).le.trans he)⟩
      rcases le_total M U with hu|hu
      · exact hh t ht.1 M ⟨hM,hu⟩
      exact le_of_not_gt fun hz => h M hu ⟨h₀,t,ht,he,hz⟩
  apply hs
  refine bounded hl ht hν hQ hH (X := X) ?_
  intro M hM t ht' he
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  exact (h₁ i M hM hi.le t ht' he).1

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
