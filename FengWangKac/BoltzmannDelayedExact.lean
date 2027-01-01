import FengWangKac.BoltzmannDelayedSeries

/-! # The exact accumulated remainder for the natural moving cutoff -/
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

def total (b : Angular) (γ A : ℝ) (u : ℝ → Velocity → ℝ) (s H c : ℝ) :=
  c^(γ+4) * ∑' i : ℕ, response b γ A u s H c (i+1)

theorem exact_remainder (ha : 0 < A) (he : γ+2 = -A) (hH : 0 < H) (hc : 0 < c) (n : ℕ) :
    remainder b γ u s (lag H) (scale H A c) n =
      c^(γ+4) * ∑ i ∈ Finset.range n, response b γ A u s H c (i+1) := by
  rw [remainder,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := lag_pos hH (i+1)
  rw [response,show lag H i - lag H (i+1) = lag H (i+1) by linarith only [twice H i],
    scale,Real.mul_rpow hc.le (by positivity),mul_left_comm (lag H (i+1)),
    (SharpTransfer.scales ht ha he).2]
  ring

theorem total_limit (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hc : 0 < c) :
    Tendsto (remainder b γ u s (lag H) (scale H A c)) atTop
      (𝓝 (total b γ A u s H c)) := by
  have hh := (summable_nat_add_iff 1).mpr (response_sum hl hs ha he hH hc)
  rw [show remainder b γ u s (lag H) (scale H A c) = _ from
    funext (exact_remainder (b := b) (u := u) (s := s) ha he hH hc)]
  exact hh.hasSum.tendsto_sum_nat.const_mul _

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
