import FengWangKac.HigherDiffusionFar

/-!
# Local singularity and the full quadratic form

The near term keeps only a first derivative of the kernel. Its inverse
square singularity is locally integrable in three dimensions. The
remaining differentiation acts on the density, where Gaussian decay
absorbs the full polynomial weight.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped ContDiff

namespace FengWangKac.HigherDiffusion

open Higher Bernstein

variable {j k : ℕ} {A α : ℝ}

private def localWeight : Velocity → ℝ :=
  (closedBall (0 : Velocity) 2).indicator (fun z => (‖z‖ ^ 2)⁻¹)

private theorem near_bound (p q : Velocity) {z : Velocity} (hz : z ≠ 0) :
    ‖D q (landauKernel p) z - far p q z‖ ≤ 10 * ‖p‖ ^ 2 / ‖z‖ ^ 2 * ‖q‖ := by
  rw [far, ← one_sub_mul, norm_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr (smoothTransition.le_one _))]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (sub_le_self _ (smoothTransition.nonneg _))).trans ?_
  exact ((fderiv ℝ (landauKernel p) z).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right (landauKernel_derivative_le p hz) (norm_nonneg _))

private theorem local_bound {f : Velocity → ℝ} {M : ℝ} {r : ℕ}
    (hf : ∀ w, ‖f w‖ * bracket w ^ r ≤ M) (p q v w : Velocity) (hne : v ≠ w) :
    ‖f w * (D q (landauKernel p) (v-w) - far p q (v-w))‖ * bracket v ^ r ≤
      (3 ^ r * M * 10 * ‖p‖ ^ 2 * ‖q‖) * localWeight (v-w) := by
  by_cases hz : ‖v-w‖ ≤ 2
  · have hmem : v-w ∈ closedBall (0 : Velocity) 2 := by simpa using hz
    rw [localWeight, indicator_of_mem hmem, norm_mul]
    have hb : bracket v ≤ 3 * bracket w := by
      linarith only [bracket_le_dist_add v w, hz, bracket_ge_one w]
    have hi := mul_le_mul
      (mul_le_mul_of_nonneg_left (near_bound p q (sub_ne_zero.mpr hne)) (norm_nonneg (f w)))
      (pow_le_pow_left₀ (bracket_pos v).le hb r) (pow_nonneg (bracket_pos v).le _) (by positivity)
    refine hi.trans ?_
    rw [mul_pow, div_eq_mul_inv]
    have he := mul_le_mul_of_nonneg_right (hf w)
      (show 0 ≤ 3 ^ r * 10 * ‖p‖ ^ 2 * ‖q‖ * (‖v-w‖ ^ 2)⁻¹ by positivity)
    linarith only [he]
  · have hmem : v-w ∉ closedBall (0 : Velocity) 2 := by simpa using hz
    rw [far_eq p q (lt_of_not_ge hz), localWeight, indicator_of_notMem hmem]
    simp

theorem near_convolution_bound (hA : 0 < A) (hα : 0 < α) (j r : ℕ) (p q : Velocity) :
    ∃ C > (0 : ℝ), ∀ {m : ℕ} {f : Velocity → ℝ}, Data m A α f → j < m →
      ∀ (J : Fin j → Fin 3) v, |∫ w, orderedD J f w *
        (D q (landauKernel p) (v-w) - far p q (v-w))| * bracket v ^ r ≤ C := by
  obtain ⟨M,hM,hm⟩ := moment hA hα j r
  let a := 3 ^ r * M * 10 * ‖p‖ ^ 2 * ‖q‖
  refine ⟨|a * ∫ z, localWeight z| + 1, by positivity, ?_⟩
  intro m f hf hj J v
  have hi : Integrable (fun w => localWeight (v-w)) :=
    (integrable_comp_sub_left localWeight v).mpr (integrable_inverse_square_ball 2)
  refine le_trans ?_ ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [← integral_sub_left_eq_self localWeight volume v]
  refine weighted_integral hi ?_
  have hb (w) : ‖orderedD J f w‖ * bracket w ^ r ≤ M := by
    refine (hm hf hj J w).trans (mul_le_of_le_one_right hM.le (exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hα).le) (sq_nonneg _)
  filter_upwards [ae_velocity_ne v] with w hne
  exact local_bound hb p q v w hne

private theorem split {m : ℕ} {f : Velocity → ℝ} (h : Data m A α f)
    (hj : j < m) (J : Fin j → Fin 3) (p q v : Velocity) :
    (∫ w, orderedD J f w * D q (landauKernel p) (v-w)) =
      (∫ w, orderedD J f w * (D q (landauKernel p) (v-w) - far p q (v-w))) +
      (∫ w, orderedD J f w * far p q (v-w)) := by
  obtain ⟨_, hw⟩ := h.weight hj J
  have hi : Integrable (fun w => orderedD J f w * D q (landauKernel p) (v-w)) :=
    (hw.landau_derivative_integrable v p).apply_continuousLinearMap q
  simp_rw [mul_sub]
  rw [integral_sub hi ((far_tail p q).product_integrable hw.integrable v), sub_add_cancel]

/-- Lemma 2.7 in a fixed quadratic direction. The constant is independent
of the density, the point of evaluation, and the higher derivatives. -/
theorem quadratic (hA : 0 < A) (hα : 0 < α) (J : Fin k → Fin 3) (hk : 0 < k)
    (p : Velocity) :
    ∃ C > (0 : ℝ), ∀ {m : ℕ} {f : Velocity → ℝ}, Data m A α f → k ≤ m →
      ∀ v, |orderedD J (fun x => landauQuadratic f x p) v| ≤ C / bracket v ^ (k+1) := by
  cases k with
  | zero => omega
  | succ j =>
    obtain ⟨K,hK,he⟩ := (far_tail p (basis (J 0))).move (Fin.tail J)
    rw [show 2+j = j+2 by omega] at hK
    obtain ⟨B,hB,hb⟩ := hK.convolution_bound hA hα
    obtain ⟨M,hM,hm⟩ := near_convolution_bound hA hα j (j+2) p (basis (J 0))
    refine ⟨M+B, by positivity, ?_⟩
    intro m f hf hj v
    have hj' : j < m := by omega
    rw [← Fin.cons_self_tail J, hf.formula hj', split hf hj', he hf hj',
      le_div_iff₀ (pow_pos (bracket_pos _) _)]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _)
      (pow_nonneg (bracket_pos v).le _)).trans ?_
    rw [add_mul]
    exact add_le_add (hm hf hj' (Fin.tail J) v) (hb hf (by omega) v)

end FengWangKac.HigherDiffusion
