import FengWangKac.BoltzmannPacketThresholdRate

/-! # One initial datum for the full equation and every large-change restriction -/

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

/-- The particle generator and the reference solution use the same threshold.
The initial density is independent of the angular law, exponent and threshold. -/
theorem retained_collisions :
    ∃ f : SchwartzMap Velocity ℝ, ∃ c C L : ℝ, ∃ h : Example f c C L,
    ∀ (b : Angular) (β : ℝ → ℝ) (ν γ l K : ℝ)
      (hb : PowerAngles b β ν (π/2) l K) (hγ : VerySoft γ),
    (∀ (u : ℝ → Velocity → ℝ) (T M D : ℝ), DensityStart b γ u f T M D →
      Lower (fun _ hn => h.slice.datum.solution hn hb.folded hγ.nonpos)
        (fun _ t => velocityLaw (u t)) γ) ∧
    ∀ (τ : ℝ) (hτ : 0 < τ),
      let W := largePart (full b γ) τ
      let u := thresholdDensity b γ τ f
      let X := fun n (hn : 2 ≤ n) => h.slice.datum.boundedFlow hn (threshold_bounded hb hγ hτ)
      u 0 =ᵐ[volume] f ∧ Equation W (fun t => velocityLaw (u t)) ∧
      (∀ t, 0 ≤ t → PositiveDensity (u t) ∧
        (∫ v, |u t v - f v|) ≤ 2*speedup (largeFrequency b γ τ)*t) ∧
      (∀ curve, Equation W curve → curve 0 = velocityLaw f →
        ∀ t, 0 ≤ t → curve t = velocityLaw (u t)) ∧ LowerRate X u γ := by
  obtain ⟨f,c,C,L,h⟩ := example_exists
  refine ⟨f,c,C,L,h,?_⟩
  intro b β ν γ l K hb hγ
  refine ⟨fun _ _ _ _ hu => h.lower hb hγ hu,?_⟩
  intro τ hτ W u X
  obtain ⟨hi,he,hp⟩ := h.threshold_equation hb hγ hτ
  exact ⟨hi,he,hp,fun _ hs h₀ _ ht => h.threshold_unique hb hγ hτ hs h₀ ht,
    h.threshold_rate hb hγ hτ⟩

end Packets

end FengWangKac.Boltzmann
