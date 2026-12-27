import FengWangKac.SharpDifferenceRadial

/-! # Recovering the value at the origin from the fourth moment of the local gradient -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}
open Set

theorem compact_weight (hc : Continuous f) (hk : HasCompactSupport f) :
    ∃ K, FluxWeight f K 1 := by
  let F := fun v => ‖f v‖ * bracket v^2 * exp (‖v‖^2)
  have hu : HasCompactSupport F := hk.norm.mul_right.mul_right
  have hv : Continuous F := by unfold F bracket; fun_prop
  obtain ⟨K,hK⟩ := hu.exists_bound_of_continuous hv
  refine ⟨K,hc.aestronglyMeasurable,(norm_nonneg _).trans (hK 0),zero_lt_one,?_⟩
  filter_upwards with w
  have he := (Real.le_norm_self _).trans (hK w)
  rw [neg_one_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact he

theorem radial_derivative (hk : tsupport f ⊆ closedBall 0 2) (z : Velocity) :
    ‖fderiv ℝ f (0-z) z / ‖z‖^3‖ ≤ ‖fderiv ℝ f (-z)‖^4 + radialCost z := by
  rw [zero_sub]
  by_cases hh : ‖z‖ < 3
  · rw [radialCost,if_pos hh]
    rcases (norm_nonneg z).eq_or_lt with he|he
    · rw [← he]; simp
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖^3)]
    refine (div_le_div_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (by positivity)).trans ?_
    convert radial_young (norm_nonneg (fderiv ℝ f (-z))) he using 1
    field_simp
  have hx : -z ∉ tsupport f := by
    intro hz
    have hv := hk hz
    rw [mem_closedBall,dist_zero_right,norm_neg] at hv
    linarith
  rw [fderiv_of_notMem_tsupport ℝ hx,ContinuousLinearMap.zero_apply,zero_div,norm_zero]
  exact add_nonneg (by positivity) (radial_nonneg _)

theorem at_origin (hs : ContDiff ℝ 1 f) (hk : tsupport f ⊆ closedBall 0 2)
    (hi : Integrable (fun z => ‖fderiv ℝ f z‖^4)) :
    4*π * |f 0| ≤ (∫ z, ‖fderiv ℝ f z‖^4) + ∫ z, radialCost z := by
  obtain ⟨K,hK⟩ := compact_weight hs.continuous
    ((isCompact_closedBall (0:Velocity) 2).of_isClosed_subset (isClosed_tsupport f) hk)
  have hn : Integrable (fun z : Velocity => ‖fderiv ℝ f (-z)‖^4) := hi.comp_neg
  let U (z : Velocity) := fderiv ℝ f (0-z) z / ‖z‖^3
  have hm : Measurable U := by
    have hd := hs.continuous_fderiv le_rfl
    unfold U
    exact ((hd.comp (continuous_const.sub continuous_id)).clm_apply
      continuous_id).measurable.div (continuous_id.norm.pow 3).measurable
  have hh := hn.add'' radial_int
  have he := ae_of_all volume (radial_derivative hk)
  have hu : Integrable U := hh.mono' hm.aestronglyMeasurable he
  have hb := norm_integral_le_of_norm_le hh he
  rw [hK.coulomb_radial_integral (hs.differentiable le_rfl) 0 hu,integral_add hn radial_int,
    integral_neg_eq_self (fun z => ‖fderiv ℝ f z‖^4) volume,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 4*π)] at hb
  exact hb

end FengWangKac.Sharp.Difference
