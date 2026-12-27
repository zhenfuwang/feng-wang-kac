import FengWangKac.BoltzmannUniformEntropy

/-! # A global density solution of the bounded-frequency equation -/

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

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

theorem density_initial (h : Clock W L) (hf : PositiveDensity f) (hm : Measurable f) :
    density W L f 0 =ᵐ[volume] f := by
  have hi := (density_positive h hf hm le_rfl).integrable
  have hz := density_start h hf hm (le_rfl : (0:ℝ) ≤ 0)
  rw [mul_zero] at hz
  have he := (integral_eq_zero_iff_of_nonneg (fun v => abs_nonneg (density W L f 0 v - f v))
    (hi.sub hf.integrable).norm).mp (le_antisymm hz (integral_nonneg fun _ => abs_nonneg _))
  exact he.mono fun _ hv => sub_eq_zero.mp (abs_eq_zero.mp hv)

theorem density_equation (h : Clock W L) (hf : PositiveDensity f) (hm : Measurable f) :
    Equation W (fun t => velocityLaw (density W L f t)) := by
  haveI := velocityLaw_prob hf
  refine ⟨fun _ ht => velocityLaw_prob (density_positive h hf hm ht),?_⟩
  intro P B hp hb t ht
  rw [density_law h hf hm ht]
  exact ((trajectory_solves h).weak P B hp hb t ht).congr
    (fun s hs => congrArg (fun μ => meanTest μ P) (density_law h hf hm hs))
    (congrArg (fun μ => meanTest μ P) (density_law h hf hm ht))

theorem density_entropy (h : Clock W L) (hf : LogSlice f c C a A B)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) (ht : 0 ≤ t) :
    EntropyPair (hf.datum.boundedFlow hn hw t) (tensorDensity (density W L f t)) :=
  transfer_product ((hf.datum.bounded_law hn hw ht).entropy_pair hf.density hf.bounds)
    hf.density (density_positive h hf.density hf.continuous.measurable ht)
    (exp_pos (-L*t)) (density_lower W L f t)

theorem global_solution (hw : W.pair.Bounded K) (hf : PositiveDensity f) (hm : Measurable f) :
    ∃ u : ℝ → Velocity → ℝ, u 0 =ᵐ[volume] f ∧ Equation W (fun t => velocityLaw (u t)) ∧
      (∀ t, 0 ≤ t → PositiveDensity (u t) ∧ ∀ v, exp (-speedup K*t)*f v ≤ u t v) ∧
      ∀ s t, 0 ≤ s → 0 ≤ t → (∫ v, |u t v - u s v|) ≤ 2*speedup K*‖t-s‖ := by
  have h := clock_of_bound hw
  exact ⟨density W (speedup K) f,density_initial h hf hm,density_equation h hf hm,
    fun t ht => ⟨density_positive h hf hm ht,density_lower _ _ _ _⟩,
    fun _ _ hs ht => density_modulus h hf hm hs ht⟩

end Uniformization

end FengWangKac.Boltzmann
