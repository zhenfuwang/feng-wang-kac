import FengWangKac.BoltzmannGradientChaosTest
import FengWangKac.BoltzmannRenewalLocation

/-! # A necessary physical gradient concentration at first failure of uniform entropic chaos -/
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
namespace GradientChaos
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial

/-- Every first failure forces at least logarithmic growth on *every* right
interval, eventually at every truncation scale in the sequence. -/
theorem obstruction (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u) :
    ∃ s ∈ singular u,
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) ∧
      ∀ t > s, ∀ᶠ n : ℕ in atTop, (n:ℝ)/2 <
        factor b * (∫ r in Ioc s t, price γ ((1/4:ℝ)^n) (u r)) := by
  obtain ⟨s,hs,hb',hp,_⟩ := Renewal.obstructed hl hf hb hν hγ hg hd hn
  refine ⟨s,⟨hs,?_⟩,hp,?_⟩
  · intro h
    obtain ⟨t,ht,hc⟩ := Spatial.local_control hl hb hν hs h
    exact hb' _ ht hc
  intro t ht
  by_contra h
  apply hb' _ ht
  exact short hl hs.le ((not_eventually.mp h).mono fun _ h => le_of_not_gt h)

theorem chaos (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (h : ∀ s ∈ singular u, ∃ t > s, test b γ u s t) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  by_contra hn
  obtain ⟨s,hs,_,hh⟩ := obstruction hl hf hb hν hγ hg hd hn
  obtain ⟨t,ht,hc⟩ := h s hs
  obtain ⟨n,hn,hn'⟩ := (Frequently.and_eventually hc (hh t ht)).exists
  exact hn'.not_ge hn

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
