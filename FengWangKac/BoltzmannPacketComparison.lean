import FengWangKac.BoltzmannPacketAssembly

/-! # Set comparisons before and after random translations -/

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

theorem long_formula [IsFiniteMeasure μ] (hm : MeasurableSet H₁) (R : ℝ) :
    longLaw R μ H₁ = ∫⁻ s, μ (longPoint s ⁻¹' H₁) ∂centers R := by
  rw [longLaw,Measure.map_apply long_meas hm,Measure.prod_apply_symm (long_meas hm)]
  rfl

theorem long_lower [IsFiniteMeasure μ] (hR : 0 < R) (hm : MeasurableSet H₁)
    (he : ∀ s ∈ segment R, ∀ v ∈ H₂, longPoint s v ∈ H₁) :
    μ H₂ ≤ longLaw R μ H₁ := by
  haveI := centers_probability hR
  rw [long_formula hm]
  have h : μ H₂ = ∫⁻ _s, μ H₂ ∂centers R := by simp
  exact h.trans_le (lintegral_mono_ae ((centers_ae R).mono fun s hs =>
    measure_mono (fun _ hv => he s hs _ hv)))

theorem long_upper [IsFiniteMeasure μ] (hR : 0 < R) (hm : MeasurableSet H₁)
    (he : ∀ s ∈ segment R, ∀ v, longPoint s v ∈ H₁ → v ∈ H₂) :
    longLaw R μ H₁ ≤ μ H₂ := by
  haveI := centers_probability hR
  rw [long_formula hm]
  have h : (∫⁻ _s, μ H₂ ∂centers R) = μ H₂ := by simp
  exact (lintegral_mono_ae ((centers_ae R).mono fun s hs =>
    measure_mono (fun _ hv => he s hs _ hv))).trans_eq h

theorem current_upper [IsFiniteMeasure μ] (hR : 0 < R) (hm : MeasurableSet H₁)
    (hl : ∀ s ∈ segment R, ∀ v, longPoint s v ∈ H₁ → v ∈ H₂)
    (hs : ∀ v, shortPoint R v ∈ H₁ → v ∈ H₂) :
    (current μ R).real H₁ ≤ 2*μ.real H₂ := by
  rw [current,measureReal_add_apply,shortLaw,Measure.real,Measure.real,
    Measure.map_apply (short_meas R) hm,two_mul]
  exact add_le_add (ENNReal.toReal_mono (measure_ne_top _ _) (long_upper hR hm hl))
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun _ hv => hs _ hv)))

theorem current_mass [IsFiniteMeasure μ] (hR : 0 < R) :
    (current μ R).real univ ≤ 2*μ.real univ :=
  current_upper hR MeasurableSet.univ (fun _ _ _ _ => trivial) (fun _ _ => trivial)

end Packets

end FengWangKac.Boltzmann
