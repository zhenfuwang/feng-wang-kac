import FengWangKac.FluxMean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A weighted density bound from the inverse-square estimate

If the density is near its weighted ceiling at v, a positive fraction
of this value persists throughout a ball with radius proportional to
the inverse sixth power of the Japanese bracket at v. This radius
exactly offsets the weight in the inverse-square integral.
-/

noncomputable section
open MeasureTheory Real Metric

namespace FengWangKac.FisherCeiling

variable {f : Velocity → ℝ} {G K I r : ℝ} {v : Velocity}

private theorem weighted_floor (hG : 0 < G) (hK : 0 < K)
    (hd : Differentiable ℝ f)
    (hg : ∀ w, ‖gradient f w‖ ≤ G * K * √K * bracket w ^ 12)
    (hr : r ≤ 1) (he : (4096 * G * K * √K * bracket v ^ 12) * r ≤ K * bracket v ^ 6 / 4)
    (hv : K * bracket v ^ 6 / 2 ≤ f v) (w : Velocity) (hw : w ∈ closedBall v r) : K * bracket v ^ 6 / 4 ≤ f w := by
  have hv' := bracket_pos v
  have hl (x : Velocity) (hx : x ∈ closedBall v 1) :
      ‖fderiv ℝ f x‖ ≤ 4096 * G * K * √K * bracket v ^ 12 := by
    have hnorm : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by simp [gradient]
    rw [hnorm]
    have hbr : bracket x ≤ 2 * bracket v := by
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [two_mul]
      exact (bracket_le_dist_add x v).trans (add_le_add (hx.trans (bracket_ge_one v)) le_rfl)
    refine (hg x).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bracket_pos x).le hbr 12) (by positivity)).trans_eq ?_)
    ring
  have hw' := closedBall_subset_closedBall hr hw
  have h := (convex_closedBall v 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) hl hw' (mem_closedBall_self zero_le_one)
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
  have hdiff : f v - f w ≤ K * bracket v ^ 6 / 4 :=
    (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans he))
  linarith only [hdiff, hv]

private theorem weighted_ball_bound {g : Velocity → ℝ} {d : ℝ} (hi : Integrable g)
    (hp : ∀ w, 0 ≤ g w) (hr : 0 < r)
    (hh : ∀ w ∈ closedBall v r, v ≠ w → d ≤ g w) :
    r ^ 3 * (π * 4 / 3) * d ≤ ∫ w, g w := by
  have hb : volume.real (closedBall v r) = r ^ 3 * (π * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  refine le_trans ?_ (setIntegral_le_integral (s := closedBall v r) hi (ae_of_all _ hp))
  rw [← hb, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_ae_restrict
    (integrableOn_const (isCompact_closedBall v r).measure_ne_top) hi.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (ae_velocity_ne v)]
    with w hw hne
  exact hh w hw hne

private theorem weighted_hardy (hn : ∀ w, 0 ≤ f w) (hK : 0 < K)
    (hi : Integrable (fun w => (‖w-v‖ ^ 2)⁻¹ * f w)) (hr : 0 < r)
    (hf : ∀ w ∈ closedBall v r, K / 4 ≤ f w) :
    r ^ 3 * (π * 4 / 3) * ((r ^ 2)⁻¹ * (K / 4)) ≤ ∫ w, (‖w-v‖ ^ 2)⁻¹ * f w := by
  refine weighted_ball_bound hi (fun w => mul_nonneg (by positivity) (hn w)) hr (v := v) ?_
  intro w hw hne
  rw [mem_closedBall, dist_eq_norm] at hw
  have hw' : 0 < ‖w-v‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hne.symm) _
  exact mul_le_mul ((inv_le_inv₀ (by positivity) hw').mpr
    (pow_le_pow_left₀ (norm_nonneg _) hw _)) (hf w hw) (by positivity) (by positivity)

private theorem weighted_at_point {s d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (_hs : 0 < s) (hsq : s ^ 2 = K) (he : r = 1 / (d * s * b ^ 6))
    (h₁ : r ^ 3 * (π * 4 / 3) * ((r ^ 2)⁻¹ * (K * b ^ 6 / 4)) ≤ I) :
    s ≤ 3 * d * I / π := by
  rw [he, ← hsq] at h₁
  field_simp at h₁ ⊢
  linarith only [h₁]

/-- A point at half the weighted ceiling suffices to bound the ceiling.
This uses no moment estimate. -/
theorem weighted_half (hG : 0 < G) (hI : 0 < I) :
    ∃ A > (0:ℝ), ∀ K : ℝ, 1 ≤ K → ∀ f : Velocity → ℝ,
      (∀ x, 0 ≤ f x) → Differentiable ℝ f →
      (∀ w, ‖gradient f w‖ ≤ G * K * √K * bracket w ^ 12) →
      ∀ v, K * bracket v ^ 6 / 2 ≤ f v → Integrable (fun w => (‖w-v‖ ^ 2)⁻¹ * f w) →
      (∫ w, (‖w-v‖ ^ 2)⁻¹ * f w) ≤ I → K ≤ A := by
  let d := 1 + 16384 * G
  have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  have hd' := zero_lt_one.trans_le hd
  refine ⟨(3 * d * I / π)^2, by positivity, ?_⟩
  intro K hK f hn hdiff hg v hv hj hI'
  let r := 1 / (d * √K * bracket v ^ 6)
  have hK' := zero_lt_one.trans_le hK
  have hb := bracket_pos v
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    refine div_le_self zero_le_one ?_
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd (Real.one_le_sqrt.mpr hK)) (one_le_pow₀ (bracket_ge_one v))
  have he : (4096 * G * K * √K * bracket v ^ 12) * r ≤ K * bracket v ^ 6 / 4 := by
    unfold r
    field_simp
    unfold d
    linarith
  have hf := weighted_floor hG hK' hdiff hg hr' he hv
  have h₁ := (weighted_hardy hn (mul_pos hK' (pow_pos hb 6)) hj hr hf).trans hI'
  have h₂ := weighted_at_point hd' hb (sqrt_pos.mpr hK') (sq_sqrt hK'.le) rfl h₁
  rw [← sq_sqrt hK'.le]
  exact pow_le_pow_left₀ (sqrt_nonneg _) h₂ _

end FengWangKac.FisherCeiling
