import FengWangKac.BoltzmannPacketExample

/-! # Logarithmic obstruction for all admissible solutions from the same initial density -/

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

theorem Example.lower (h : Example f c C L) (hb : PowerAngles b β ν₀ (π/2) l K)
    (hγ : VerySoft γ) (hu : DensityStart b γ u f T M D) :
    Lower (fun _ hn => h.slice.datum.solution hn hb.folded hγ.nonpos)
      (fun _ t => velocityLaw (u t)) γ :=
  hu.lower h.slice h.data hb hγ

/-- The datum and its constants precede both the collision kernel and the reference solution.
The estimate uses extended relative entropy, including when the reference has zeros. -/
theorem logarithmic_lower :
    ∃ f : SchwartzMap Velocity ℝ, ∃ c C L : ℝ, ∃ h : Example f c C L,
      ∀ (b : Angular) (β : ℝ → ℝ) (ν γ l K : ℝ)
        (hb : PowerAngles b β ν (π/2) l K) (hγ : VerySoft γ)
        (u : ℝ → Velocity → ℝ) (T M D : ℝ), DensityStart b γ u f T M D →
      Lower (fun _ hn => h.slice.datum.solution hn hb.folded hγ.nonpos)
        (fun _ t => velocityLaw (u t)) γ := by
  obtain ⟨f,c,C,L,h⟩ := example_exists
  exact ⟨f,c,C,L,h,fun _ _ _ _ _ _ hb hγ _ _ _ _ hu => h.lower hb hγ hu⟩

theorem Example.normalized (h : Example f c C L) (hb : PowerAngles b β ν₀ (π/2) l K)
    (hγ : VerySoft γ) (hu : DensityStart b γ u f T M D)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), PositiveDensity (u t) ∧
      ∀ n : ℕ, ∀ hn : 2 ≤ n, EntropyPair (h.slice.datum.solution hn hb.folded hγ.nonpos t)
        (tensorDensity (u t))) :
    ∃ d : ℝ, 0 < d ∧ ∃ times : ℕ → ℝ, (∀ n, 0 < times n) ∧ Tendsto times atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, times n ≤ (n:ℝ)^((-5:ℝ)/6) ∧
        times n ≤ (log n)^((6-γ)/2) * (n:ℝ)^((-7:ℝ)/8) ∧
        ∀ hn : 2 ≤ n, d * log n ^ 3 / (n:ℝ) ≤
          normalizedEntropy (h.slice.datum.solution hn hb.folded hγ.nonpos (times n))
            (tensorDensity (u (times n))) :=
  (h.lower hb hγ hu).normalized he

end Packets

end FengWangKac.Boltzmann
