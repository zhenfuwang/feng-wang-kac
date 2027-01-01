import FengWangKac.BoltzmannDelayedSlope

/-! # A moving cutoff criterion for time-uniform entropic chaos -/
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

theorem slope_obstruction (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u) :
    ∃ s ∈ singular u,
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) ∧
      ∀ H > (0:ℝ), ∃ η > (0:ℝ), ∀ α < 2/(-γ-2), ∀ c > (0:ℝ), ∀ M : ℝ,
        Budget b γ (-γ-2) u s H c M α →
        η * ((2:ℝ)^(2/(-γ-2)-α)-1) < exp M * c^(γ+4) := by
  obtain ⟨s,hs,hp,hh⟩ := schedules hl hf hb hν hγ hg hd hn
  exact ⟨s,hs,hp,fun H hH => (hh H hH).slope hH (by linarith only [S.below]) (by ring)⟩

/-- The intercept may diverge as the cutoff decreases. The slope can also
depend on the requested tolerance. -/
theorem variable_chaos (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (h : ∀ s ∈ singular u, (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) →
      ∃ H > (0:ℝ), ∀ ε > (0:ℝ), ∃ α < 2/(-γ-2), ∃ c > (0:ℝ), ∃ M : ℝ,
        Budget b γ (-γ-2) u s H c M α ∧
        exp M * c^(γ+4) ≤ ε * ((2:ℝ)^(2/(-γ-2)-α)-1)) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  by_contra hn
  obtain ⟨s,hs,hp,hh⟩ := slope_obstruction hl hf hb hν hγ hg hd hn
  obtain ⟨H,hH,h₁⟩ := h s hs hp
  obtain ⟨η,hη,h₂⟩ := hh H hH
  obtain ⟨α,hα,c,hc,M,h₃,h₄⟩ := h₁ η hη
  exact (h₂ α hα c hc M h₃).not_ge h₄

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
