import FengWangKac.BoltzmannOsgoodInterval

/-! # One-sided comparison implies factorization at all positive times -/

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
variable {T₀ f₀ L₂ R₁ r₀' α₀ Z₀ : ℝ}

def RightControl (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ s ≥ 0, ∃ t > s, ShortControl b γ u s t

theorem Mixture.agree_all (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hr : RightControl b γ u) (ht : 0 ≤ t) : mixtureGap A₀ u t = 0 := by
  obtain ⟨C,hC,hg⟩ := A₀.growth H
  refine propagate_zero hC (A₀.initial H) (fun t ht => (A₀.gap_range H ht).1) hg ?_ ht
  intro s hs hz
  obtain ⟨a,ha,hc⟩ := hr s hs
  exact ⟨a,ha,fun r hh => A₀.agree H hs hh.1 (hc.restrict (Ioc_subset_Ioc_right hh.2)) hz⟩

theorem RightControl.factor (hr : RightControl b γ u) (H : S.Limit φ u) (hb : First b)
    (hu : Hierarchy b γ f I U₀) (ht : 0 ≤ t) (k : ℕ) :
    U₀ k t =ᵐ[volume] tensorDensity (u t) := by
  obtain ⟨A₀⟩ := build_mixture hu hb S.soft S.base (fun _ h => h.deFinetti)
  exact A₀.factor H ht (A₀.agree_all H hr ht) k

theorem RightControl.unique (hr : RightControl b γ u) (H : S.Limit φ u) (hb : First b)
    {U₁ : ∀ k, ℝ → Configuration k → ℝ}
    (hu : Hierarchy b γ f I U₀) (hv : Hierarchy b γ f J U₁)
    (ht : 0 ≤ t) (k : ℕ) : U₀ k t =ᵐ[volume] U₁ k t :=
  (hr.factor H hb hu ht k).trans (hr.factor H hb hv ht k).symm

theorem RightControl.pair (hr : RightControl b γ u) (H : S.Limit φ u) (hb : First b) (I : ℝ) :
    PairUnique b γ f I := by
  intro U V hU hV
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hr.unique H hb hU hV (le_of_lt ht) 2

theorem RightControl.chaos (hr : RightControl b γ u) (H : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    UniformChaos (particles hf.slice hb.folded hγ) u :=
  chaos_of_unique H hf hb hν hγ hg hd (hr.pair H (first_of_power hb hν) _)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
