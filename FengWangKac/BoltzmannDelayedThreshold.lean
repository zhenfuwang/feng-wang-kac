import FengWangKac.BoltzmannDelayedExcess

/-! # A criterion using only the finitely many intervals above a positive threshold -/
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

theorem threshold_budget (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hc : 0 < c) (hα : 0 < α) :
    Budget b γ A u s H c (∑' i, excess b γ A u s H c α i) α := by
  obtain ⟨N,hN⟩ := finite_excess hl hs ha he hH hc hα
  rw [tsum_eq_sum (s := Finset.range N) (fun i hi =>
    hN i (le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))))]
  exact excess_budget hN

/-- For each fixed c the sum has finite support. The required saving below
the logarithmic threshold may grow arbitrarily slowly. -/
theorem threshold_chaos (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (h : ∀ s ∈ singular u, (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) →
      ∃ H > (0:ℝ), ∃ α ∈ Ioo (0:ℝ) (2/(-γ-2)), ∀ B : ℝ, ∃ c > (0:ℝ),
        (∑' i, excess b γ (-γ-2) u s H c α i) ≤ (γ+4)*log c⁻¹ - B) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  by_contra hn
  obtain ⟨s,hs,hp,hh⟩ := slope_obstruction hl hf hb hν hγ hg hd hn
  obtain ⟨H,hH,α,hα,h₁⟩ := h s hs hp
  obtain ⟨η,hη,h₂⟩ := hh H hH
  obtain ⟨c,hc,h₃⟩ := h₁ (-log (η*((2:ℝ)^(2/(-γ-2)-α)-1)))
  have hw := threshold_budget hl hs.1.le (show 0 < -γ-2 by linarith only [S.below])
    (by ring) hH hc hα.1
  have hx := logarithmic hη hα.2 hc (h₂ α hα.2 c hc _ hw)
  rw [sub_neg_eq_add,add_comm] at h₃
  exact hx.not_ge h₃

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
