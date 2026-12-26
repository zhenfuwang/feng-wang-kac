import FengWangKac.GaussianPoincarePath

/-!
# Gaussian Poincaré inequality for the standard Maxwellian in dimension three

The Gaussian product is invariant along the rotation, so Fubini reduces
the integrated path cost to the directional variance at angle zero.
A finite Gaussian Dirichlet integral suffices for the double integral of
squared differences to be finite.
-/

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace

namespace FengWangKac
namespace GaussianRotation

variable {g : Velocity → ℝ}

theorem cost_integral (hg : ContDiff ℝ 1 g)
    (hd : Integrable (fun x => ‖gradient g x‖ ^ 2 * maxwellian x)) :
    Integrable (cost g) (volume.prod volume) ∧
    (∫ z, cost g z ∂volume.prod volume) = ∫ x, ‖gradient g x‖ ^ 2 * maxwellian x := by
  have he (x y : Velocity) : cost g (x,y) =
      ⟪gradient g x,y⟫_ℝ ^ 2 * maxwellian y * maxwellian x := by
    simp only [cost, slope]
    ring
  have h (x : Velocity) :
      (∫ y, cost g (x,y)) = ‖gradient g x‖ ^ 2 * maxwellian x := by
    simp only [he, integral_mul_const, integral_inner_sq_maxwellian]
  have hi : Integrable (cost g) (volume.prod volume) := by
    refine (integrable_prod_iff (continuous_cost hg).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with x
      simp only [he]
      exact (integrable_inner_sq_maxwellian _).mul_const _
    · simp only [Real.norm_of_nonneg (cost_nonneg _ _), h]
      exact hd
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [h]

theorem rotated_cost (hg : ContDiff ℝ 1 g)
    (hd : Integrable (fun x => ‖gradient g x‖ ^ 2 * maxwellian x)) (t : ℝ) :
    Integrable (fun z => cost g (turn t z)) (volume.prod volume) ∧
    (∫ z, cost g (turn t z) ∂volume.prod volume) = ∫ x, ‖gradient g x‖ ^ 2 * maxwellian x := by
  obtain ⟨hi, he⟩ := cost_integral hg hd
  have hp := preserving t
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  rw [← integral_map hp.measurable.aemeasurable (continuous_cost hg).aestronglyMeasurable,
    hp.map_eq, he]

theorem integrated_cost (hg : ContDiff ℝ 1 g)
    (hd : Integrable (fun x => ‖gradient g x‖ ^ 2 * maxwellian x)) :
    Integrable (fun z => ∫ t in Ioc 0 (π / 2), cost g (turn t z)) (volume.prod volume) ∧
    (∫ z, (∫ t in Ioc 0 (π / 2), cost g (turn t z)) ∂volume.prod volume) =
      (π / 2) * ∫ x, ‖gradient g x‖ ^ 2 * maxwellian x := by
  let J := Ioc 0 (π / 2)
  let F (t : ℝ) (z : Pair) := cost g (turn t z)
  have hc : Continuous (Function.uncurry F) := (continuous_cost hg).comp continuous_turn
  have hi : Integrable (Function.uncurry F) ((volume.restrict J).prod (volume.prod volume)) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun t => (rotated_cost hg hd t).1
    · simp only [Function.uncurry, F, Real.norm_of_nonneg (cost_nonneg _ _),
        fun t => (rotated_cost hg hd t).2]
      exact continuous_const.integrableOn_Ioc
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap hi]
  simp only [F, fun t => (rotated_cost hg hd t).2, J, setIntegral_const, volume_real_Ioc,
    sub_zero, max_eq_left (half_pos pi_pos).le, smul_eq_mul]

end GaussianRotation

open GaussianRotation

/-- Pairwise Gaussian Poincaré inequality obtained by the rotation method. -/
theorem maxwellian_poincare_pair (g : Velocity → ℝ) (hg : ContDiff ℝ 1 g)
    (hd : Integrable (fun x => ‖gradient g x‖ ^ 2 * maxwellian x)) :
    Integrable (fun z : Velocity × Velocity =>
      (g z.1 - g z.2) ^ 2 * maxwellian z.1 * maxwellian z.2) (volume.prod volume) ∧
    (∫ x, ∫ y, (g x - g y) ^ 2 * maxwellian x * maxwellian y) ≤
      (π / 2) ^ 2 * ∫ x, ‖gradient g x‖ ^ 2 * maxwellian x := by
  obtain ⟨hi, he⟩ := integrated_cost hg hd
  let F (z : Pair) := (g z.1 - g z.2) ^ 2 * maxwellian z.1 * maxwellian z.2
  have hc : Continuous F :=
    ((((hg.continuous.comp continuous_fst).sub (hg.continuous.comp continuous_snd)).pow 2).mul
      (continuous_maxwellian.comp continuous_fst)).mul (continuous_maxwellian.comp continuous_snd)
  have hF : Integrable F (volume.prod volume) := by
    refine (hi.const_mul (π / 2)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with z
    have hn : 0 ≤ F z := mul_nonneg (mul_nonneg (sq_nonneg _) (maxwellian_pos _).le)
      (maxwellian_pos _).le
    rw [Real.norm_of_nonneg hn]
    exact path_bound hg z
  refine ⟨hF,?_⟩
  change (∫ x, ∫ y, F (x,y)) ≤ _
  rw [← integral_prod F hF]
  refine (integral_mono hF (hi.const_mul (π / 2)) (path_bound hg)).trans_eq ?_
  rw [integral_const_mul, he, sq, mul_assoc]

/-- The two-point estimate in the normalization used for the ground state
transform in Section 6. -/
theorem maxwellian_poincare (g : Velocity → ℝ) (hg : ContDiff ℝ 1 g)
    (hd : Integrable (fun x => ‖gradient g x‖ ^ 2 * maxwellian x)) :
    (∫ x, ∫ y, (g x - g y) ^ 2 * maxwellian x * maxwellian y) ≤
      (π / 2) ^ 2 * ∫ x, ‖gradient g x‖ ^ 2 * maxwellian x :=
  (maxwellian_poincare_pair g hg hd).2

end FengWangKac
