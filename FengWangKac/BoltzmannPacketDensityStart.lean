import FengWangKac.BoltzmannPacketTaylor

/-! # Passing from density hypotheses to the weak one-particle expansion -/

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

structure BoundedDensityAt (f : Velocity → ℝ) (D : ℝ) : Prop where
  integrable : Integrable f
  nonneg : ∀ᵐ v, 0 ≤ f v
  mass : (∫ v, f v) = 1
  bound : ∀ᵐ v, f v ≤ D

theorem BoundedDensityAt.probability (h : BoundedDensityAt f D) :
    IsProbabilityMeasure (velocityLaw f) := by
  constructor
  rw [velocityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable h.nonneg,h.mass,ENNReal.ofReal_one]

theorem BoundedDensityAt.capped (h : BoundedDensityAt f D) : Capped (velocityLaw f) D := by
  obtain ⟨v,hv,hw⟩ := (h.nonneg.and h.bound).exists
  exact Capped.density h.probability (hv.trans hw) h.bound

structure DensityStart (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ)
    (f : Velocity → ℝ) (T L D : ℝ) : Prop where
  time : 0 < T
  initial : u 0 =ᵐ[volume] f
  nonneg : 0 ≤ L
  data : BoundedDensityAt f D
  bounded : ∀ t ∈ Icc 0 T, BoundedDensityAt (u t) D
  distance : ∀ t ∈ Icc 0 T, (∫ v, |u t v - f v|) ≤ L*t
  weak : ∀ t ∈ Icc 0 T, ∀ ψ : Velocity → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    WeakTest (fun t => velocityLaw (u t)) t (variation b γ ψ) ψ

theorem DensityStart.early (h : DensityStart b γ u f T L D) :
    Early b γ (fun t => velocityLaw (u t)) (velocityLaw f) T L D where
  time := h.time
  initial := withDensity_congr_ae (h.initial.mono (fun _ hx => congrArg ENNReal.ofReal hx))
  nonneg := h.nonneg
  probability := fun _ ht => (h.bounded _ ht).probability
  bounded := fun _ ht => (h.bounded _ ht).capped
  close := fun _ ht => close_of_l1 (h.bounded _ ht).integrable (h.bounded _ ht).nonneg
    h.data.integrable h.data.nonneg (h.distance _ ht)
  weak := h.weak

theorem DensityStart.taylor (h : DensityStart b γ u f T L D) (hb : b.Folded) (hγ : VerySoft γ)
    (ht : t ∈ Icc 0 T) (hd : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hA : Curvature ψ A) :
    |(∫ v, u t v * ψ v) - (∫ v, f v * ψ v) -
      t*meanPair (variation b γ ψ) (velocityLaw f) (velocityLaw f)| ≤
      2*(A*rowCost b γ D)*L*t^2 := by
  have hx := h.early.taylor hb hγ ht hd hc hA
  rw [velocity_integral (h.bounded t ht).integrable (h.bounded t ht).nonneg,
    velocity_integral h.data.integrable h.data.nonneg] at hx
  exact hx

end Packets

end FengWangKac.Boltzmann
