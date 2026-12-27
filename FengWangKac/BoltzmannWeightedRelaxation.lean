import FengWangKac.BoltzmannEnvelopeDifference
import FengWangKac.BoltzmannUniformRelaxation

/-! # Uniform Maxwell relaxation in Gaussian weighted C² norms -/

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

theorem exp_interpolation {x y z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : z ≤ C*exp x) (hy : z ≤ C*exp y) (hC : 0 ≤ C) :
    z ≤ C*exp ((1-r)*x + r*y) := by
  rcases le_total x y with he|he
  · refine hx.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
    linarith only [mul_le_mul_of_nonneg_left he hr]
  refine hy.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC)
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr')]

theorem weighted_interpolation (hB : 0 < B) (hB' : B < B') (hC : 0 ≤ C)
    {z : ℝ} (h₁ : z ≤ C * fourierDecay b t) (h₂ : z ≤ bell C (1/(2*B)) v) :
    z ≤ bell (C * exp (-((1-B/B')/8)*b.betaTwo*t)) (1/(2*B')) v := by
  have hp := hB.trans hB'
  rw [bell,mul_assoc,← exp_add]
  have he := exp_interpolation (div_nonneg hB.le hp.le)
    ((div_le_one hp).mpr hB'.le) h₁ (show z ≤ C*exp (-(1/(2*B))*‖v‖^2) from h₂) hC
  refine he.trans_eq ?_
  congr 2
  field_simp

/-- The constants are selected before the angular kernel, time, and initial law.
This is the weighted relaxation lemma in the Maxwell argument. -/
theorem maxwell_relaxation (ha : 0 < a) (hτ : 0 ≤ τ) (hB' : a+τ < B') :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ {μ : Measure Velocity} [IsProbabilityMeasure μ], LaplaceBound μ τ →
      ∀ {b : Angular}, b.Cutoff → ∀ {t : ℝ}, 0 ≤ t →
      GaussianC2 (wildDensity b a μ t - thermal (a+temperature μ) 0)
        (C*exp (-c*b.betaTwo*t)) (1/(2*B')) := by
  obtain ⟨B,hB,hB₁⟩ := exists_between hB'
  have hp := (add_pos_of_pos_of_nonneg ha hτ).trans hB
  have hp' := hp.trans hB₁
  let C := max 1 (max (envelopeAmplitude a τ B) (uniformAmplitude a τ))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₁ : uniformAmplitude a τ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h₂ : envelopeAmplitude a τ B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨C,(1-B/B')/8,hC,div_pos (sub_pos.mpr ((div_lt_one hp').mpr hB₁)) (by norm_num),?_⟩
  intro μ hμ h b hb t ht
  have hu := wildDensity_uniform_relaxation h hb ha ht
  have hv := wildDensity_envelope h hb ha ht hB
  have he (v : Velocity) (z : ℝ) (hz : z ≤ uniformAmplitude a τ * fourierDecay b t)
      (hz' : z ≤ bell (envelopeAmplitude a τ B) (1/(2*B)) v) :
      z ≤ bell (C * exp (-((1-B/B')/8)*b.betaTwo*t)) (1/(2*B')) v :=
    weighted_interpolation hp hB₁ hC.le
      (hz.trans (mul_le_mul_of_nonneg_right h₁ (fourierDecay_pos b t).le))
      (hz'.trans (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le))
  exact ⟨by positivity,by positivity,hu.smooth,
    fun v => he v _ (hu.value v) (hv.value v),fun v => he v _ (hu.first v) (hv.first v),
    fun v => he v _ (hu.second v) (hv.second v)⟩

end FengWangKac.Boltzmann
