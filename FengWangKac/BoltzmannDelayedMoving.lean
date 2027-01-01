import FengWangKac.BoltzmannDelayedLogarithmic

/-! # A necessary bound on the accumulated errors at variable cutoffs -/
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

/-- Use the elapsed time at the near end of each interval for normalization. -/
def cost (γ H α : ℝ) (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (R i)^(γ+4) * lag H (i+1)^(1-α)

theorem moving_bound (hH : 0 < H) (hr : ∀ i, 0 < R₂ i)
    (hw : ∀ i, growth b γ u s (lag H) R₂ i * lag H i^α ≤ K) (n : ℕ) :
    remainder b γ u s (lag H) R₂ n ≤ K * cost γ H α R₂ n := by
  rw [remainder,cost,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc K]
  exact term hH (hr i) α i (hw (i+1))

/-- The tolerance depends on the starting time and the horizon, but is uniform
over the slope, the truncations and the growth constant. -/
theorem Necessary.moving (hn : Necessary b γ A u s H) (hH : 0 < H) :
    ∃ η > (0:ℝ), ∀ α ≤ 2/A, ∀ K > (0:ℝ), ∀ R : ℕ → ℝ, (∀ i, 0 < R i) →
      (∀ i, growth b γ u s (lag H) R i * lag H i^α ≤ K) →
      ∀ᶠ n in atTop, η < K * cost γ H α R n := by
  obtain ⟨η,hη,h⟩ := hn
  refine ⟨η,hη,fun α hα K hK R hr hw => ?_⟩
  obtain ⟨δ,hδ,hh⟩ := h K hK
  filter_upwards [(lag_limit H).eventually (gt_mem_nhds (lt_min hδ zero_lt_one))]
    with n hsmall
  obtain ⟨hd,h1⟩ := lt_min_iff.mp hsmall
  rcases hh _ _ (grid hH hr) (by simp [lag]) n hd with h₁|h₁
  · have he := Real.rpow_le_rpow_of_exponent_ge (lag_pos hH n) h1.le hα
    exact False.elim (h₁.not_ge ((mul_le_mul_of_nonneg_left he
      (growth_pos n).le).trans (hw n)))
  exact h₁.trans_le (moving_bound hH hr hw n)

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
