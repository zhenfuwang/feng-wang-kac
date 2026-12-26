import FengWangKac.SharpSmoothGhostPair
import FengWangKac.SharpRosenthalTest

/-!
# Integrating out the independent copy

The centered square increases when the independent copy is inserted.
The cost on the right splits into an ordinary and a likelihood-weighted
second moment. Both identities hold for arbitrary bounded scalar tests.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {U W R : α → ℝ} {a : ℝ}

omit [IsProbabilityMeasure μ] in
theorem mul_test (h : Integrable R μ) (hu : Test U) :
    Integrable (fun x => R x * U x) μ := by
  obtain ⟨C,hC⟩ := hu.bound
  have hi := h.bdd_mul hu.meas.aestronglyMeasurable
    ⟨C,fun x => by simpa only [Real.norm_eq_abs] using hC x⟩
  simp only [mul_comm (U _)] at hi
  exact hi

theorem power_int (h : Integrable R μ) (hR : 0 ≤ᵐ[μ] R) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Integrable (fun x => R x ^ a) μ := by
  refine (h.add'' (integrable_const 1)).mono' (h.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hR] with x hx
  change 0 ≤ R x at hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx a)]
  rcases le_total (R x) 1 with h|h
  · exact (Real.rpow_le_one hx h ha).trans (le_add_of_nonneg_left hx)
  exact (Real.rpow_le_self_of_one_le h ha').trans (le_add_of_nonneg_right zero_le_one)

theorem centered_square (hu : Test U) (c : ℝ) :
    (c - ∫ x, U x ∂μ)^2 ≤ ∫ x, (c - U x)^2 ∂μ := by
  let b := ∫ x, U x ∂μ
  have h := integral_mono ((hu.integ μ |>.const_mul (2*(b-c))).add'' (integrable_const (c^2-b^2)))
    (((Test.const c).sub hu).pow 2 |>.integ μ)
    (fun x => show 2*(b-c)*U x + (c^2-b^2) ≤ (c-U x)^2 by nlinarith only [sq_nonneg (U x-b)])
  rw [integral_add ((hu.integ μ).const_mul _) (integrable_const _),integral_const_mul,
    integral_const] at h
  simp only [measureReal_univ_eq_one,one_smul] at h
  unfold b at h
  linarith only [h]

theorem left_integral (hu : Test U) (h : Integrable R μ) (hR : 0 ≤ᵐ[μ] R) :
    Integrable (fun z => R z.1 * ‖U z.1 - U z.2‖^2) (μ.prod μ) ∧
    Integrable (fun x => R x * (U x - ∫ y, U y ∂μ)^2) μ ∧
    (∫ x, R x * (U x - ∫ y, U y ∂μ)^2 ∂μ) ≤ ∫ z, R z.1 * ‖U z.1 - U z.2‖^2 ∂μ.prod μ := by
  simp only [Real.norm_eq_abs,sq_abs]
  have hi := mul_test ((measurePreserving_fst (ν := μ)).integrable_comp_of_integrable h)
    (((hu.comp (measurable_fst (α := α) (β := α))).sub (hu.comp measurable_snd)).pow 2)
  have hj := mul_test h ((hu.sub (Test.const (∫ y, U y ∂μ))).pow 2)
  refine ⟨hi,hj,?_⟩
  simp only [Function.comp_apply] at hi
  rw [integral_prod _ hi]
  refine integral_mono_ae hj hi.integral_prod_left ?_
  filter_upwards [hR] with x hx
  simp only [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (centered_square (μ := μ) hu (U x)) hx

theorem right_integral (hw : Test W) (h : Integrable R μ) (hm : (∫ x, R x ∂μ) = 1)
    (c : ℝ) :
    Integrable (fun z => (R z.1 + 1 + c) * (2 * (W z.1 + W z.2))) (μ.prod μ) ∧
    (∫ z, (R z.1 + 1 + c) * (2 * (W z.1 + W z.2)) ∂μ.prod μ) =
      2 * ((∫ x, R x * W x ∂μ) + (3 + 2*c) * ∫ x, W x ∂μ) := by
  let A := fun x => R x + 1 + c
  have ha : Integrable A μ := (h.add'' (integrable_const _)).add'' (integrable_const _)
  have ht := hw.comp (measurable_fst (α := α) (β := α)) |>.add (hw.comp measurable_snd)
  have hi := mul_test ((measurePreserving_fst (ν := μ)).integrable_comp_of_integrable ha)
    ((Test.const 2).mul ht)
  refine ⟨hi,?_⟩
  have hm' : (∫ x, A x ∂μ) = 2 + c := by
    unfold A
    rw [integral_add (h.add'' (integrable_const _)) (integrable_const _),
      integral_add h (integrable_const _),integral_const,integral_const,hm]
    simp only [measureReal_univ_eq_one,one_smul]
    ring
  have hw' : (∫ x, A x * W x ∂μ) = (∫ x, R x * W x ∂μ) + (1+c) * ∫ x, W x ∂μ := by
    unfold A
    simp_rw [add_mul,one_mul]
    rw [integral_add ((mul_test h hw).add'' (hw.integ μ)) ((hw.integ μ).const_mul _),
      integral_add (mul_test h hw) (hw.integ μ),integral_const_mul]
    ring
  have he (z : α × α) : (R z.1 + 1 + c) * (2 * (W z.1 + W z.2)) =
      2 * (A z.1 * W z.1 + A z.1 * W z.2) := by unfold A; ring
  have ih : Integrable (fun z => A z.1 * W z.1) (μ.prod μ) :=
    (measurePreserving_fst (ν := μ)).integrable_comp_of_integrable (mul_test ha hw)
  simp_rw [he]
  rw [integral_const_mul,integral_add ih (ha.mul_prod (hw.integ μ)),
    integral_fun_fst (fun x => A x * W x),integral_prod_mul,hm',hw']
  simp only [measureReal_univ_eq_one,one_smul]
  ring

end FengWangKac.Sharp.Ghost
