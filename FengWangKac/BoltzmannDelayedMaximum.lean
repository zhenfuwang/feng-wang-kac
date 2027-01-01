import FengWangKac.BoltzmannDelayedTotal

/-! # Attainment of the optimal intercept for every positive slope -/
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

def offset (b : Angular) (γ A : ℝ) (u : ℝ → Velocity → ℝ)
    (s H c α : ℝ) (n : ℕ) :=
  (∑ i ∈ Finset.range n, bill b γ u s (lag H) (scale H A c) i) - α*(n*log 2)

theorem offset_step (n : ℕ) :
    offset b γ A u s H c α (n+1) = offset b γ A u s H c α n +
      bill b γ u s (lag H) (scale H A c) n - α*log 2 := by
  rw [offset,offset,Finset.sum_range_succ,Nat.cast_succ]
  ring

theorem maximum (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hc : 0 < c) (hα : 0 < α) :
    ∃ n, Budget b γ A u s H c (offset b γ A u s H c α n) α := by
  have hp : 0 < α*log 2 := mul_pos hα (log_pos (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((bill_limit hl hs ha he hH hc).eventually (gt_mem_nhds hp))
  let F := offset b γ A u s H c α
  have h₀ : (Finset.range (N+1)).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨n,_,h⟩ := Finset.exists_max_image (Finset.range (N+1)) F h₀
  have hw (k : ℕ) : F k ≤ F n := by
    induction k with
    | zero => exact h 0 (Finset.mem_range.mpr (by omega))
    | succ k ih =>
      by_cases hk : k < N
      · exact h _ (Finset.mem_range.mpr (by omega))
      refine le_trans ?_ ih
      unfold F
      rw [offset_step]
      exact sub_le_iff_le_add.mpr (add_le_add_left (hN k (le_of_not_gt hk)).le _)
  exact ⟨n,fun k => sub_le_iff_le_add.mp (hw k)⟩

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
