import FengWangKac.BoltzmannCubicScale

/-! # Fourier gain comparison with a common additive error -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem splitProduct_sub (h₁ : ∀ ξ, ‖φ₁ ξ‖ ≤ 1) (h₂ : ∀ ξ, ‖φ₂ ξ‖ ≤ 1)
    (ξ : Velocity) (σ : Direction) :
    ‖splitProduct φ₁ φ₁ ξ σ - splitProduct φ₂ φ₂ ξ σ‖ ≤
    ‖φ₁ (splitFreq ξ σ).1 - φ₂ (splitFreq ξ σ).1‖ +
    ‖φ₁ (splitFreq ξ σ).2 - φ₂ (splitFreq ξ σ).2‖ := by
  let X := (splitFreq ξ σ).1
  let Y := (splitFreq ξ σ).2
  rw [show splitProduct φ₁ φ₁ ξ σ - splitProduct φ₂ φ₂ ξ σ =
      (φ₁ X - φ₂ X) * φ₁ Y + φ₂ X * (φ₁ Y - φ₂ Y) by unfold splitProduct X Y; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (h₁ _))
    (mul_le_of_le_one_left (norm_nonneg _) (h₂ _))

theorem gain_comparison (hb : b.Cutoff) (hc : Continuous φ₁) (hc' : Continuous φ₂)
    (h₁ : ∀ ξ, ‖φ₁ ξ‖ ≤ 1) (h₂ : ∀ ξ, ‖φ₂ ξ‖ ≤ 1)
    (ξ : Velocity) {H : Direction → ℝ} (hi : Integrable H (angleLaw b (freqAxis ξ)))
    (hh : ∀ σ, ‖φ₁ (splitFreq ξ σ).1 - φ₂ (splitFreq ξ σ).1‖ +
      ‖φ₁ (splitFreq ξ σ).2 - φ₂ (splitFreq ξ σ).2‖ ≤ H σ) :
    ‖transformedGain b φ₁ φ₁ ξ - transformedGain b φ₂ φ₂ ξ‖ ≤
      ∫ σ, H σ ∂angleLaw b (freqAxis ξ) := by
  unfold transformedGain
  rw [← integral_sub (angle_integrable hb _ (splitProduct_continuous hc hc ξ))
    (angle_integrable hb _ (splitProduct_continuous hc' hc' ξ))]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ fun σ =>
    (splitProduct_sub h₁ h₂ _ _).trans (hh σ))

theorem cubic_gain (hb : b.Cutoff) (hc : Continuous φ₁) (hc' : Continuous φ₂)
    (h₁ : ∀ ξ, ‖φ₁ ξ‖ ≤ 1) (h₂ : ∀ ξ, ‖φ₂ ξ‖ ≤ 1) (hA : 0 ≤ A)
    (hh : ∀ ξ, ‖φ₁ ξ - φ₂ ξ‖ ≤ A * ‖ξ‖^3 + M) (ξ : Velocity) :
    ‖transformedGain b φ₁ φ₁ ξ - transformedGain b φ₂ φ₂ ξ‖ ≤
      A * (‖ξ‖^3 * (1-b.variance/4)) + 2*M := by
  haveI := angleLaw_prob hb (freqAxis ξ)
  have hi := (splitCubes_integrable hb ξ).const_mul A
  refine (gain_comparison hb hc hc' h₁ h₂ ξ (hi.add (integrable_const (2*M))) ?_).trans ?_
  · intro σ
    refine (add_le_add (hh _) (hh _)).trans_eq ?_
    simp only [Pi.add_apply,splitCubes]
    ring
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _),integral_const_mul,
    show (∫ _ : Direction, 2*M ∂angleLaw b (freqAxis ξ)) = 2*M by simp]
  exact add_le_add (mul_le_mul_of_nonneg_left (cubic_average hb ξ).2 hA) le_rfl

theorem quadratic_gain (hb : b.Cutoff) (hc : Continuous φ₁) (hc' : Continuous φ₂)
    (h₁ : ∀ ξ, ‖φ₁ ξ‖ ≤ 1) (h₂ : ∀ ξ, ‖φ₂ ξ‖ ≤ 1)
    (hh : ∀ ξ, ‖φ₁ ξ - φ₂ ξ‖ ≤ A * ‖ξ‖^2 + M) (ξ : Velocity) :
    ‖transformedGain b φ₁ φ₁ ξ - transformedGain b φ₂ φ₂ ξ‖ ≤ A * ‖ξ‖^2 + 2*M := by
  haveI := angleLaw_prob hb (freqAxis ξ)
  refine (gain_comparison hb hc hc' h₁ h₂ ξ (integrable_const (A * ‖ξ‖^2 + 2*M)) ?_).trans_eq
    (by simp)
  intro σ
  refine (add_le_add (hh _) (hh _)).trans_eq ?_
  rw [← split_energy ξ σ]
  ring

end FengWangKac.Boltzmann
