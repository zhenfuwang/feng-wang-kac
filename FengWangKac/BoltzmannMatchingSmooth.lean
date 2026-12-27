import FengWangKac.BoltzmannMatchingVariation

/-! # A compact product perturbation of the observed matching score -/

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

namespace Matching

def smooth (R : ℝ) (Φ : Configuration n → ℝ) (V : Configuration n) :=
  ∫ Y, tensorDensity SmoothProfile.kernel Y * Φ (V + R⁻¹ • Y)

def observable (R : ℝ) (E : Set Pair) (V : Configuration n) :=
  smooth R (score E) V

theorem smooth_meas (hm : Measurable Φ) (R : ℝ) : Measurable (smooth R Φ) := by
  have h : Continuous (tensorDensity (N := n) SmoothProfile.kernel) := by
    unfold tensorDensity
    exact continuous_finset_prod _ fun i _ => SmoothProfile.smooth.continuous.comp
      (continuous_apply i)
  have hu : Measurable (fun p : Configuration n × Configuration n =>
      tensorDensity SmoothProfile.kernel p.2 * Φ (p.1 + R⁻¹ • p.2)) :=
    (h.measurable.comp measurable_snd).mul (hm.comp (by fun_prop))
  exact hu.stronglyMeasurable.integral_prod_right'.measurable

theorem observable_meas (hE : MeasurableSet A₁) (R : ℝ) :
    Measurable (observable (n := n) R A₁) := smooth_meas (score_meas hE) R

theorem smooth_integrable (hm : Measurable Φ) (hb : ∀ V, ‖Φ V‖ ≤ B)
    (R : ℝ) (V : Configuration n) :
    Integrable (fun Y => tensorDensity SmoothProfile.kernel Y * Φ (V + R⁻¹ • Y)) := by
  have hu : Measurable (fun Y => Φ (V + R⁻¹ • Y)) := hm.comp (by fun_prop)
  simpa only [mul_comm] using
    (tensorDensity_integrable SmoothProfile.integrable).bdd_mul hu.aestronglyMeasurable
      ⟨B,fun _ => hb _⟩

theorem score_norm (E : Set Pair) (V : Configuration n) : ‖score E V‖ ≤ (n:ℝ)/2 :=
  (Real.norm_of_nonneg (score_bounds _ _).1).le.trans (score_bounds _ _).2

theorem noise_support (V : Configuration n)
    (h : tensorDensity SmoothProfile.kernel V ≠ 0) (i : Fin n) : ‖V i‖ ≤ 1 := by
  apply SmoothProfile.support
  apply subset_tsupport
  exact fun hz => h (Finset.prod_eq_zero (Finset.mem_univ i) hz)

theorem smooth_le (hm : Measurable Φ) (hb : ∀ V, ‖Φ V‖ ≤ B)
    (he : ∀ Y : Configuration n, (∀ i, ‖Y i‖ ≤ 1) → Φ (V + R⁻¹ • Y) ≤ c) :
    smooth R Φ V ≤ c := by
  have hi := tensorDensity_integrable (N := n) SmoothProfile.integrable
  refine (integral_mono (smooth_integrable hm hb R V) (hi.mul_const c) (fun Y => ?_)).trans_eq ?_
  · by_cases h : tensorDensity SmoothProfile.kernel Y = 0
    · rw [h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (he Y (noise_support _ h))
      (tensorDensity_nonneg SmoothProfile.nonneg _)
  rw [integral_mul_const,tensorDensity_mass_one SmoothProfile.mass,one_mul]

theorem observable_bounds (hE : MeasurableSet A₁) (R : ℝ) (V : Configuration n) :
    observable R A₁ V ∈ Icc 0 ((n:ℝ)/2) :=
  ⟨integral_nonneg fun _ => mul_nonneg (tensorDensity_nonneg SmoothProfile.nonneg _)
    (score_bounds _ _).1,smooth_le (score_meas hE) (score_norm A₁) fun _ _ => (score_bounds _ _).2⟩

theorem observable_norm (hE : MeasurableSet A₁) (R : ℝ) (V : Configuration n) :
    ‖observable R A₁ V‖ ≤ (n:ℝ)/2 :=
  (Real.norm_of_nonneg (observable_bounds hE R V).1).le.trans (observable_bounds hE R V).2

theorem observable_le (hE : MeasurableSet A₁)
    (he : ∀ x y a b : Velocity, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      (x + R⁻¹ • a,y + R⁻¹ • b) ∈ A₁ → (x,y) ∈ A₂) (V : Configuration n) :
    observable R A₁ V ≤ score A₂ V := by
  refine smooth_le (score_meas hE) (score_norm A₁) fun Y hY => ?_
  exact Nat.cast_le.mpr (number_mono (Subset.refl _) fun i _ j _ _ => he _ _ _ _ (hY i) (hY j))

end Matching

end FengWangKac.Boltzmann
