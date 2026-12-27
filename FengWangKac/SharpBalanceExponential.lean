import FengWangKac.SharpBalanceCauchy

/-! # Exponentially growing vector tests of the first marginal gradient -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


variable {c Q C : ℝ}

def expCost (c Q C : ℝ) := √(exp (c+(3+2*C)^2/(4*c)) * Q)

theorem exp_test (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hs : Measurable (g+f)) (hc : 0 < c) (hq : Common.Tail (g+f) c Q)
    (hp : 0 ≤ B) (hy : Measurable Y) (he : ∀ v, ‖Y v‖ ≤ B * exp (C*bracket v)) :
    Integrable (fun v => ⟪φ v,Y v⟫_ℝ * g v) ∧
    |∫ v, ⟪φ v,Y v⟫_ℝ * g v| ≤ B * expCost c Q C * √D := by
  have hu (v) : 0 ≤ (g+f) v := add_nonneg (t.pos v) (h.profile.pos v).le
  have hm : Measurable bracket := by unfold bracket; fun_prop
  let A := 3+2*C
  have ha := hq.test hc hs hu (r := 1) zero_lt_one
    (show Measurable (fun v => exp (A * bracket v)) by fun_prop) (A := A)
    (fun v => (abs_of_pos (exp_pos _)).le)
  have hi := ha.int
  have hb := ha.bound
  simp only [Real.rpow_one,abs_of_pos (exp_pos _),one_mul] at hi hb
  have h₀ (v) : ‖bracket v^3 * ‖Y v‖^2 * g v‖ ≤
      B^2 * (exp (A*bracket v) * (g+f) v) := by
    have hv := bracket_pos v
    have hg := t.pos v
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ bracket v^3 * ‖Y v‖^2 * g v),← mul_assoc]
    refine mul_le_mul ?_ (le_add_of_nonneg_right (h.profile.pos v).le) hg (by positivity)
    have hw : bracket v ≤ exp (bracket v) :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    calc
      _ ≤ exp (bracket v)^3 * (B*exp (C*bracket v))^2 := by gcongr; exact he v
      _ = _ := by
        rw [mul_pow,← exp_nat_mul,← exp_nat_mul,mul_left_comm,← exp_add]
        congr 2
        unfold A
        push_cast
        ring
  have ia : Integrable (fun v => bracket v^3 * ‖Y v‖^2 * g v) := by
    refine (hi.const_mul (B^2)).mono' ?_ (ae_of_all _ h₀)
    exact ((hm.pow_const 3).mul (hy.norm.pow_const 2)).aestronglyMeasurable.mul
      t.int.aestronglyMeasurable
  have hb' := (integral_mono ia (hi.const_mul (B^2))
    fun v => (Real.le_norm_self _).trans (h₀ v))
  rw [integral_const_mul] at hb'
  obtain ⟨hx,hy'⟩ := metric_test h t hy ia (hb'.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _)))
  refine ⟨hx,hy'.trans_eq ?_⟩
  rw [sqrt_mul (sq_nonneg _),sqrt_sq hp,mul_comm]
  rfl

end FengWangKac.Sharp.Balance
