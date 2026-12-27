import FengWangKac.BoltzmannPacketTubeCost
import FengWangKac.BoltzmannPacketInformationAE

/-! # A uniform inverse-time lower bound along packet scales -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

def WindowCost (W : Rate) (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop, ∀ t ∈ window (scale j),
    ENNReal.ofReal (d * scale j ^ 6 / t) ≤ information W (u t) (3*scale j)

theorem cost_of_concentration [IsProbabilityMeasure μ] (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hα : 0 < α) (hL : 0 ≤ L)
    (hs : ∀ᶠ j in atTop, AtScale μ (scale j) α M)
    (hu : ∀ᶠ j in atTop, ∀ t ∈ window (scale j), ∃ g,
      PlainDensity g ∧ u t =ᵐ[volume] g ∧ Close (velocityLaw g) μ (L*t) ∧
      Concentration (velocityLaw g) (scale j) (t*intensity γ (scale j)) C) :
    WindowCost (largeRate b γ) u := by
  have hw := largeRate_bounded hb hγ
  have ha := tubeFactor_pos hb γ hα
  have hz := zoneFactor_pos ν₀ D M
  refine ⟨tubeFactor b γ α ^ 2 / ((|C|+1)*zoneFactor ν₀ D M),by positivity,?_⟩
  filter_upwards [hs,hu,scale_top.eventually (eventually_ge_atTop (100 : ℝ)),
    scale_top.eventually (tube_gain (M := M) hb hγ hα hL),
    scale_top.eventually (zone_gain (μ := μ) (M := M) (α := α) (clock_of_bound hw)
      (largePart_le _ _) hb hγ hL)] with j hj ht hr hl hh t h
  obtain ⟨g,hg,he,hc,hm⟩ := ht t h
  rw [information_ae _ he]
  exact tube_cost hw hg hr (time_bounds h).1 (intensity_pos γ (scale_pos j)) ha hz hm
    (hl t h μ g hj hg hc) (hh t h g hj hg hc)

theorem DensityStart.window_cost (he : DensityStart b γ u f T L B)
    (hd : Data (velocityLaw f)) (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    WindowCost (largeRate b γ) u := by
  haveI := he.data.probability
  obtain ⟨α,M,hα,hM,hs⟩ := hd
  refine cost_of_concentration (C := concentrationCost ν₀ D M) hb hγ hα he.nonneg hs ?_
  filter_upwards [hs,scale_top.eventually (time_contained he.time),
    scale_top.eventually (he.early.concentration hb hγ hM)] with j hj ht hc t hw
  obtain ⟨g,hg,heq,hl⟩ := (he.bounded t (ht t hw)).representative
  refine ⟨g,hg,heq,?_⟩
  rw [← hl]
  exact ⟨he.early.close t (ht t hw),hc hj.transverse hj.split.some t hw⟩

end Packets

end FengWangKac.Boltzmann
