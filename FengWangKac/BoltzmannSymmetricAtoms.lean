import FengWangKac.BoltzmannTwoPoint
import FengWangKac.BoltzmannMaxwellTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The symmetric two-atom example and its anisotropic covariance -/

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
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

open Sums.TwoPoint

theorem coin_average (v w : Velocity) (P : Velocity → ℝ) :
    (∫ y, P y ∂coin v w) = (P v + P w)/2 := by
  have hi (x : Velocity) : Integrable P (Measure.dirac x) := integrable_dirac (by finiteness)
  rw [coin,integral_smul_measure,integral_add_measure (hi v) (hi w),integral_dirac,integral_dirac]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  ring

theorem coin_laplace (v : Velocity) : LaplaceBound (coin v (-v)) (‖v‖^2) := by
  intro ξ
  have he : (∫ y, exp ⟪y,ξ⟫_ℝ ∂coin v (-v)) = Real.cosh ⟪v,ξ⟫_ℝ := by
    rw [coin_average,inner_neg_left,Real.cosh_eq]
  refine ⟨Integrable.of_integral_ne_zero (he.trans_ne (Real.cosh_pos _).ne'),?_⟩
  rw [he]
  exact (Real.cosh_le_exp_half_sq _).trans (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (inner_squared_le v ξ) two_pos.le))

theorem coin_anisotropy (v : Velocity) :
    anisotropy (coin v (-v)) v = 2*‖v‖^4/3 := by
  rw [anisotropy,temperature,secondForm,coin_average,coin_average,inner_neg_left,norm_neg,
    real_inner_self_eq_norm_sq]
  ring

variable [IsProbabilityMeasure μ]

theorem maxwell_second_gap (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (ht : 0 < t) (he : anisotropy μ ξ ≠ 0) :
    secondForm (velocityLaw (smear a μ)) ξ ≠ secondForm (maxwellLaw b a μ t) ξ := by
  have ht' : relaxation b t < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (by have := b.second_pos; positivity)) ht)
  have hz : 0 ≠ (1-relaxation b t) * anisotropy μ ξ :=
    (mul_ne_zero (sub_pos.mpr ht').ne' he).symm
  have h₀ : velocityLaw (smear a μ) = maxwellLaw b a μ 0 := by
    rw [maxwellLaw,maxwellDensity_zero h ha hb]
  rw [h₀,maxwellLaw_second h ha hb le_rfl,maxwellLaw_second h ha hb ht.le,
    show relaxation b 0 = 1 by simp [relaxation]]
  intro heq
  exact hz (by linarith only [heq])

end FengWangKac.Boltzmann
