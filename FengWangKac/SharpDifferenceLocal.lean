import FengWangKac.SharpDifferenceOrigin
import FengWangKac.SharpFirstMajor
import FengWangKac.FluxCutoff

/-! # A uniform pointwise estimate from two fourth moments -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

def localized (u : Velocity → ℝ) (v z : Velocity) := fluxCutoff 1 z * u (v+z)

theorem localized_smooth (hu : ContDiff ℝ 1 u) (v : Velocity) :
    ContDiff ℝ 1 (localized u v) :=
  ((fluxCutoff_smooth 1).of_le (by simp)).mul (hu.comp (contDiff_const.add contDiff_id))

theorem localized_support (u : Velocity → ℝ) (v : Velocity) :
    tsupport (localized u v) ⊆ closedBall 0 2 := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! he
  have hf : 2 * (1:ℝ) ≤ bracket z := by linarith only [he,norm_le_bracket z]
  exact hz (by rw [localized,fluxCutoff_zero zero_lt_one hf,zero_mul])

theorem localized_le (hu : ContDiff ℝ 1 u) (v z : Velocity)
    (hb : ‖fderiv ℝ (fluxCutoff 1) z‖ ≤ B) :
    ‖fderiv ℝ (localized u v) z‖^4 ≤
      8 * (‖fderiv ℝ u (v+z)‖^4 + B^4 * ‖u (v+z)‖^4) := by
  have hh : Differentiable ℝ (fun w => u (v+w)) :=
    (hu.differentiable le_rfl).comp (differentiable_const _ |>.add differentiable_id)
  unfold localized
  rw [fderiv_fun_mul (fluxCutoff_diff _ _) (hh z),fderiv_comp_add_left]
  have hc : ‖fluxCutoff 1 z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (fluxCutoff_nonneg _ _)]
    exact fluxCutoff_le_one _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans ?_
  rw [norm_smul,norm_smul,mul_comm ‖u (v+z)‖]
  have ht := add_le_add (mul_le_of_le_one_left (norm_nonneg (fderiv ℝ u (v+z))) hc)
    (mul_le_mul_of_nonneg_right hb (norm_nonneg (u (v+z))))
  refine (pow_le_pow_left₀ (by positivity) ht 4).trans ?_
  simpa only [mul_pow] using First.add_fourth ‖fderiv ℝ u (v+z)‖ (B * ‖u (v+z)‖)

theorem sup_estimate (A B : ℝ) :
    ∃ C > (0:ℝ), ∀ u : Velocity → ℝ, ContDiff ℝ 1 u →
      Integrable (fun v => ‖u v‖^4) → (∫ v, ‖u v‖^4) ≤ A →
      Integrable (fun v => ‖fderiv ℝ u v‖^4) → (∫ v, ‖fderiv ℝ u v‖^4) ≤ B →
      ∀ v, |u v| ≤ C := by
  obtain ⟨K,hK,hk⟩ := fluxCutoff_uniform
  let C := (8 * (B + K^4 * A) + ∫ z, radialCost z) / (4*π)
  refine ⟨1+|C|,by positivity,fun u hs hi ha hj hb v => ?_⟩
  have hi' : Integrable (fun z => ‖u (v+z)‖^4) := hi.comp_add_left v
  have hj' : Integrable (fun z => ‖fderiv ℝ u (v+z)‖^4) := hj.comp_add_left v
  have hu := (hj'.add'' (hi'.const_mul (K^4))).const_mul 8
  have hp := localized_smooth hs v
  have he (z) := localized_le hs v z (hk 1 zero_lt_one z)
  have hw : Integrable (fun z => ‖fderiv ℝ (localized u v) z‖^4) := by
    refine hu.mono' (((hp.continuous_fderiv le_rfl).norm.pow 4).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖fderiv ℝ (localized u v) z‖^4)]
    exact he z
  have hz := at_origin hp (localized_support _ _) hw
  have h₀ : localized u v 0 = u v := by
    rw [localized,fluxCutoff_one (by simp [bracket]),one_mul,add_zero]
  rw [h₀] at hz
  have hl := integral_mono hw hu he
  rw [integral_const_mul,integral_add hj' (hi'.const_mul _),integral_const_mul,
    integral_add_left_eq_self (fun z => ‖u z‖^4),
    integral_add_left_eq_self (fun z => ‖fderiv ℝ u z‖^4)] at hl
  refine le_trans (b := C) ?_ ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  unfold C
  rw [le_div_iff₀ (by positivity : 0 < 4*π),mul_comm]
  exact hz.trans (add_le_add (hl.trans (mul_le_mul_of_nonneg_left
    (add_le_add hb (mul_le_mul_of_nonneg_left ha (by positivity))) (by norm_num))) le_rfl)

end FengWangKac.Sharp.Difference
