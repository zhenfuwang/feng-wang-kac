import FengWangKac.BoltzmannDelayedLogLoss

/-! # A finite sum over intervals above a fixed comparison threshold -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

def excess (b : Angular) (γ A : ℝ) (u : ℝ → Velocity → ℝ)
    (s H c α : ℝ) (i : ℕ) :=
  max (bill b γ u s (lag H) (scale H A c) i - α*log 2) 0

theorem finite_excess (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hc : 0 < c) (hα : 0 < α) :
    ∃ N : ℕ, ∀ i ≥ N, excess b γ A u s H c α i = 0 := by
  have hp : 0 < α*log 2 := mul_pos hα (log_pos (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((bill_limit hl hs ha he hH hc).eventually (gt_mem_nhds hp))
  exact ⟨N,fun i hi => max_eq_right (sub_nonpos.mpr (hN i hi).le)⟩

theorem excess_budget (hn : ∀ i ≥ n, excess b γ A u s H c α i = 0) :
    Budget b γ A u s H c (∑ i ∈ Finset.range n, excess b γ A u s H c α i) α := by
  let X := excess b γ A u s H c α
  have hp (k : ℕ) : offset b γ A u s H c α k ≤ ∑ i ∈ Finset.range k, X i := by
    induction k with
    | zero => simp [offset]
    | succ k ih =>
      rw [offset_step,Finset.sum_range_succ,add_sub_assoc]
      exact add_le_add ih (le_max_left _ _)
  have hw (k : ℕ) (hk : n ≤ k) :
      (∑ i ∈ Finset.range k, X i) = ∑ i ∈ Finset.range n, X i := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [Finset.sum_range_succ,ih,show X k = 0 from hn k hk,add_zero]
  intro k
  apply sub_le_iff_le_add.mp
  apply (hp k).trans
  rcases le_total n k with h|h
  · exact (hw k h).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun i _ _ => le_max_right _ _

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
