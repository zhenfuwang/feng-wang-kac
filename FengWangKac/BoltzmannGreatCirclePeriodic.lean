import FengWangKac.BoltzmannGreatCircleParseval

/-! # The real translation inequality for a differentiable periodic function -/

noncomputable section
open MeasureTheory Real Set Filter AddCircle
open scoped ENNReal InnerProductSpace Topology
namespace FengWangKac.Boltzmann
namespace Fisher.GreatCircle

local instance : Fact (0 < π) := ⟨Real.pi_pos⟩

variable {s t : ℝ} {H J : ℝ → ℝ} {g h : C(AddCircle π, ℂ)}

def complexProfile (hp : Function.Periodic H π) (hc : Continuous H) : C(AddCircle π, ℂ) where
  toFun := (show Function.Periodic (fun r => (H r : ℂ)) π from
    fun r => congrArg Complex.ofReal (hp r)).lift
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (Complex.continuous_ofReal.comp hc)

theorem period_derivative (hp : Function.Periodic H π)
    (hd : ∀ r, HasDerivAt H (J r) r) : Function.Periodic J π := by
  intro t
  have hh := (hd (t+π)).comp t ((hasDerivAt_id' t).add_const π)
  rw [mul_one,show H ∘ (fun x => x+π) = H from funext hp] at hh
  exact hh.unique (hd t)

theorem interval_norm (g : C(AddCircle π, ℂ)) :
    (∫ t in Ioc (0:ℝ) π, ‖g t‖^2) = π * ∫ t, ‖g t‖^2 ∂haarAddCircle := by
  have he := AddCircle.integral_preimage π 0 (fun x => ‖g x‖^2)
  rw [zero_add,volume_eq_smul_haarAddCircle,integral_smul_measure,
    ENNReal.toReal_ofReal pi_pos.le,smul_eq_mul] at he
  exact he

theorem periodic_shift (hp : Function.Periodic H π)
    (hd : ∀ r, HasDerivAt H (J r) r) (hc : Continuous J) (s : ℝ) :
    (∫ t in Ioc (0:ℝ) π, (H (t+s)-H t)^2) ≤ sin s^2 * ∫ t in Ioc (0:ℝ) π, J t^2 := by
  let G := complexProfile hp (continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt)
  let D := complexProfile (period_derivative hp hd) hc
  have hh : Derivative G D := fun t => (hd t).ofReal_comp
  have he (t : ℝ) : ‖shift G s t‖^2 = (H (t+s)-H t)^2 := by
    change ‖G ((t : AddCircle π)+s) - G t‖^2 = _
    rw [← AddCircle.coe_add]
    change ‖(H (t+s) : ℂ) - H t‖^2 = _
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hj (t : ℝ) : ‖D t‖^2 = J t^2 := by
    change ‖(J t : ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [← he,← hj]
  rw [interval_norm,interval_norm,mul_left_comm (sin s^2)]
  exact mul_le_mul_of_nonneg_left (translated hh s) pi_pos.le

end Fisher.GreatCircle

end FengWangKac.Boltzmann
