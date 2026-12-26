import FengWangKac.SharpCommonEstimates

/-! # All real moment exponents, including order one -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Common

variable {u s : Velocity → ℝ} {c M A B r h : ℝ}

theorem Moment.reduce (m : Moment s u (r+1) A) (hr : 1 ≤ r)
    (hc : 0 < c) (hs : ∀ v, 0 ≤ s v) (hm : Measurable s)
    (ht : Tail s c M) : Moment s u r (A+M) := by
  refine moment_of_le m.meas hm hs (m.int.add ht.int)
    ((integral_add' m.int ht.int).trans_le (add_le_add m.bound ht.bound)) fun v => ?_
  rw [Pi.add_apply,mul_comm (s v),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (hs v)
  rcases le_total |u v| 1 with hx|hx
  · exact (Real.rpow_le_one (abs_nonneg _) hx (zero_le_one.trans hr)).trans
      ((one_le_exp (by positivity)).trans (le_add_of_nonneg_left (by positivity)))
  exact (Real.rpow_le_rpow_of_exponent_le hx (le_add_of_nonneg_right zero_le_one)).trans
    (le_add_of_nonneg_right (exp_pos _).le)

theorem Moment.unscale {j : ℕ} (m : Moment s (fun v => h^j * u v) r A)
    (hh : 0 < h) (hr : 0 < r) (hs : ∀ v, 0 ≤ s v) :
    Integrable (fun v => |u v|^r * s v) ∧ weightedNorm s u r ≤ A ^ r⁻¹ / h^j := by
  have hi := m.int
  have hb := m.bound
  simp_rw [abs_mul,abs_of_pos (pow_pos hh j),
    Real.mul_rpow (pow_pos hh j).le (abs_nonneg _),mul_assoc] at hi hb
  rw [integral_const_mul] at hb
  have hw := Real.rpow_pos_of_pos (pow_pos hh j) r
  have hu : 0 ≤ ∫ v, |u v|^r * s v :=
    integral_nonneg fun v => mul_nonneg (by positivity) (hs v)
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hw.ne') _).mp hi,?_⟩
  have he := Real.rpow_le_rpow (mul_nonneg hw.le hu) hb (inv_nonneg.mpr hr.le)
  rw [Real.mul_rpow hw.le hu,Real.rpow_rpow_inv (pow_pos hh j).le hr.ne'] at he
  exact (le_div_iff₀ (pow_pos hh j)).mpr (by rw [mul_comm]; exact he)

theorem Moment.enlarge (m : Moment s u r A) (hab : A ≤ B) : Moment s u r B :=
  ⟨m.meas,m.int,m.bound.trans hab⟩

end FengWangKac.Sharp.Common
