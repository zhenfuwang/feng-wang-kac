import FengWangKac.BoltzmannPacketTaylorDistance
import FengWangKac.BoltzmannPacketTaylorWindow

/-! # The gain obstruction from an initial Taylor expansion -/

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

open Tilt

/-- The expansion at zero also suffices to obtain the gain obstruction without
a weak formulation at positive times. -/
theorem taylor_cost (hf : LogSlice f c C a A L) (hd : Data (velocityLaw f))
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (ht : 0 < T)
    (hu : ∀ t ∈ Icc (0:ℝ) T, PositiveDensity (u t))
    (he : QuadraticStart b γ f u T M) : WindowCost (largeRate b γ) u := by
  haveI := velocityLaw_prob hf.density
  obtain ⟨α,P,hα,hP,hi⟩ := hd
  obtain ⟨B,hB,hx⟩ := taylor_expansion hf (hi.mono fun _ h => h.transverse) hb hγ ht hu he
  obtain ⟨D,hD,hc⟩ := taylor_distance hf.density ht hu he
  refine cost_of_concentration (C := concentrationCost ν₀ K P) hb hγ hα hD hi ?_
  filter_upwards [hi,hx,scale_top.eventually (time_contained ht),
    scale_top.eventually (expansion_concentration hγ hb hB hP)] with j hj hy ht' hz t hw
  obtain ⟨hp,he'⟩ := hy t hw
  exact ⟨u t,plain hp,EventuallyEq.rfl,hc t (ht' t hw),hz t hw _ _ hj.split.some he'⟩

theorem Example.classical_cost (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ)
    (hu : Decay.ClassicalFlow b γ u T M) (hf : u 0 = f) :
    CostObstruction (largeRate b γ) u := by
  subst f
  exact (taylor_cost h.slice h.data hb hγ hu.time (hu.reference hb.folded hγ h.slice).density
    (hu.quadratic hb.folded hγ h.slice.density)).obstruction

end Packets

end FengWangKac.Boltzmann
