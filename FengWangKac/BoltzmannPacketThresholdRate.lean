import FengWangKac.BoltzmannPacketRetained

/-! # The normalized lower bound for the globally constructed threshold solution -/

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

def LowerRate (X : ∀ n, 2 ≤ n → ℝ → State n) (u : ℝ → Velocity → ℝ) (γ : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ ∃ times : ℕ → ℝ, (∀ n, 0 < times n) ∧ Tendsto times atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, times n ≤ (n:ℝ)^((-5:ℝ)/6) ∧
      times n ≤ (log n)^((6-γ)/2) * (n:ℝ)^((-7:ℝ)/8) ∧
      ∀ hn : 2 ≤ n, d * log n ^ 3 / (n:ℝ) ≤
        normalizedEntropy (X n hn (times n)) (tensorDensity (u (times n)))

theorem Example.threshold_rate (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (hτ : 0 < τ) :
    LowerRate (fun _ hn => h.slice.datum.boundedFlow hn (threshold_bounded hb hγ hτ))
      (thresholdDensity b γ τ f) γ := by
  obtain ⟨h₀,he,hp⟩ := h.threshold_equation hb hγ hτ
  have hi : velocityLaw (thresholdDensity b γ τ f 0) = velocityLaw f :=
    withDensity_congr_ae (h₀.mono (fun _ hx => congrArg ENNReal.ofReal hx))
  apply (h.threshold hb hγ hτ he hi).normalized
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 ≤ t := (show 0 < t from ht).le
  have hw := threshold_bounded hb hγ hτ
  exact ⟨(hp t ht').1,fun _ hn => density_entropy (clock_of_bound hw) h.slice hn hw ht'⟩

theorem Example.threshold_unique (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (hτ : 0 < τ)
    (he : Equation (largePart (full b γ) τ) curve) (h₀ : curve 0 = velocityLaw f)
    (ht : 0 ≤ t) : curve t = velocityLaw (thresholdDensity b γ τ f t) := by
  obtain ⟨hi,hs,_⟩ := h.threshold_equation hb hγ hτ
  apply he.unique hs (clock_of_bound (threshold_bounded hb hγ hτ)) _ ht
  rw [h₀]
  exact withDensity_congr_ae (hi.symm.mono (fun _ hx => congrArg ENNReal.ofReal hx))

end Packets

end FengWangKac.Boltzmann
