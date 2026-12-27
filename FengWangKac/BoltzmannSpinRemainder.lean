import FengWangKac.BoltzmannSpinLinear

/-! # The velocity-integrated quadratic remainder at a single angle -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

theorem shiftedError_bound (hs : FoldAngle s) (hP : FactorBounds P a Λ)
    (hA : TestBound A L) (hB : SupBound B L) (v : Velocity) (x : Spin) :
    |shiftedError P A B v s x| ≤ 16*Λ*L^2*sin s^2 *
      (spinWeight x * veil a (partner v x) + spinWeight x * veil a (partner v x + recoil s x)) := by
  have hl := hA.nonneg
  have ht := hP.pos
  have hv := veil_pos a (partner v x)
  have hw := veil_pos a (partner v x + recoil s x)
  rw [shiftedError,shiftedGain,spinLoss,shiftedLinear,← sub_mul,← sub_mul,abs_mul]
  refine (mul_le_mul (hP.product_remainder hA v _ _) (hB.bound _) (abs_nonneg _) (by positivity)).trans ?_
  have he : ‖recoil s x‖^2 ≤ 4*sin s^2 * spinWeight x := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hs.recoil_le x) 2).trans ?_
    rw [mul_pow,sq_abs,mul_pow,spinWeight]
    nlinarith [sq_nonneg (sin s)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hl).trans_eq ?_
  ring

theorem shiftedError_control (hγ : VerySoft γ) (hs : FoldAngle s) (hP : FactorBounds P a Λ)
    (hA : TestBound A L) (hB : SupBound B L) (v : Velocity) :
    Integrable (shiftedError P A B v s) (spinLaw γ) ∧
      |∫ x, shiftedError P A B v s x ∂spinLaw γ| ≤
        32*Λ*L^2*veilCost a γ * sin s^2 := by
  have ht := hP.pos
  have h := ((spin_veil hγ hP.temperature v).add (recoil_veil hγ hP.temperature hs v)).scale
    (show 0 ≤ 16*Λ*L^2*sin s^2 by positivity)
  have hm : Continuous (shiftedError P A B v s) := by
    have hd := shiftedLinear_continuous hP hA hB v s
    have hp := hP.smooth.continuous
    have ha := hA.smooth.continuous
    have hb := hB.continuous
    unfold shiftedError shiftedGain spinLoss
    fun_prop
  exact (h.trans (show _ ≤ 32*Λ*L^2*veilCost a γ*sin s^2 from le_of_eq (by ring))).control
    hm.measurable (shiftedError_bound hs hP hA hB v)

theorem shiftedGain_integral (hγ : VerySoft γ) (hs : FoldAngle s) (hP : FactorBounds P a Λ)
    (hA : TestBound A L) (hB : SupBound B L) (v : Velocity) :
    (∫ x, shiftedGain P A B v s x ∂spinLaw γ) =
      (∫ x, shiftedError P A B v s x ∂spinLaw γ) + ∫ x, spinLoss P A B v x ∂spinLaw γ := by
  have hi := (shiftedError_control hγ hs hP hA hB v).1
  have hj := shiftedLinear_integrable hγ hP hA hB v s
  have hk := (gain_loss_integrable hγ hP hA.sup hB v s).2
  have he : shiftedGain P A B v s = fun x => shiftedError P A B v s x +
      shiftedLinear P A B v s x + spinLoss P A B v x := by
    funext x
    rw [shiftedError,sub_add_cancel,sub_add_cancel]
  rw [he,integral_add (f := fun x => shiftedError P A B v s x + shiftedLinear P A B v s x)
    (hi.add hj) hk,integral_add hi hj,
    shiftedLinear_zero hP hA hB,add_zero]

end FengWangKac.Boltzmann
