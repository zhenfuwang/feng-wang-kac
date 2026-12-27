import FengWangKac.BoltzmannUniformProbe

/-! # The entropy lower bound for every solution with a fixed deflection threshold -/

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
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

open Uniformization

theorem threshold_expansion (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (hτ : 0 < τ)
    (he : Equation (largePart (full b γ) τ) curve) (h₀ : curve 0 = velocityLaw f) :
    ∀ᶠ j in atTop, ∀ t ∈ window (scale j), IsProbabilityMeasure (curve t) ∧
      Expansion (velocityLaw f) (curve t) b γ (scale j) t
        (probeCost (speedup (largeFrequency b γ τ))) := by
  obtain ⟨_,_,_,_,hi⟩ := h.data
  have hw := clock_of_bound (threshold_bounded hb hγ hτ)
  filter_upwards [hi,scale_top.eventually (eventually_ge_atTop 100)] with j hj hr t ht
  refine ⟨he.prob t (time_bounds ht).1.le,?_⟩
  rw [← h₀]
  exact he.expansion hw hb (largePart_le _ _) hr ht (by rw [h₀]; exact hj.transverse)

theorem Example.threshold (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (hτ : 0 < τ)
    (he : Equation (largePart (full b γ) τ) curve) (h₀ : curve 0 = velocityLaw f) :
    Lower (fun _ hn => h.slice.datum.boundedFlow hn (threshold_bounded hb hγ hτ))
      (fun _ => curve) γ :=
  threshold_lower h.slice h.data hb hγ hτ (probeCost_nonneg _)
    (threshold_expansion h hb hγ hτ he h₀)

def thresholdDensity (b : Angular) (γ τ : ℝ) (f : Velocity → ℝ) :=
  Uniformization.density (largePart (full b γ) τ) (speedup (largeFrequency b γ τ)) f

theorem Example.threshold_equation (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (hτ : 0 < τ) :
    thresholdDensity b γ τ f 0 =ᵐ[volume] f ∧
    Equation (largePart (full b γ) τ) (fun t => velocityLaw (thresholdDensity b γ τ f t)) ∧
    ∀ t, 0 ≤ t → PositiveDensity (thresholdDensity b γ τ f t) ∧
      (∫ v, |thresholdDensity b γ τ f t v - f v|) ≤ 2*speedup (largeFrequency b γ τ)*t := by
  have hw := clock_of_bound (threshold_bounded hb hγ hτ)
  have hf := h.slice.density
  have hm := h.slice.continuous.measurable
  exact ⟨density_initial hw hf hm,density_equation hw hf hm,fun _ ht =>
    ⟨density_positive hw hf hm ht,density_start hw hf hm ht⟩⟩

end Packets

end FengWangKac.Boltzmann
