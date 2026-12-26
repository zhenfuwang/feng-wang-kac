import FengWangKac.Flux
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Interpolating a cubic gradient estimate and an arbitrary moment

On a ball of radius proportional to `f v / bracket v ^ 3`, the density
stays above half its value at the center. The volume in dimension three
only costs nine powers of the weight. A moment of order `k + 9` thus
implies decay of order `k / 4`, including fractional orders.
-/

noncomputable section
open MeasureTheory Real Metric

namespace FengWangKac

variable {f : Velocity → ℝ} {G K M B : ℝ}

namespace MomentQuadratic

private theorem half_value (hG : 0 < G) (hB : 0 < B) (hb : 8 * G ≤ B)
    (hd : Differentiable ℝ f) (hg : ∀ w, ‖gradient f w‖ ≤ G * bracket w ^ 3)
    {v : Velocity} {r : ℝ} (hr : r ≤ 1) (he : (B * bracket v ^ 3) * r = f v / 2)
    (w : Velocity) (hw : w ∈ closedBall v r) : f v / 2 ≤ f w := by
  have hv := bracket_pos v
  have hl (x : Velocity) (hx : x ∈ closedBall v 1) :
      ‖fderiv ℝ f x‖ ≤ B * bracket v ^ 3 := by
    have hnorm : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by simp [gradient]
    rw [hnorm]
    have hbr : bracket x ≤ 2 * bracket v := by
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [two_mul]
      exact (bracket_le_dist_add x v).trans (add_le_add (hx.trans (bracket_ge_one v)) le_rfl)
    refine (hg x).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bracket_pos x).le hbr 3) hG.le).trans ?_)
    rw [mul_pow, ← mul_assoc, show G * (2 : ℝ) ^ 3 = 8 * G by ring]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hw' : w ∈ closedBall v 1 := closedBall_subset_closedBall hr hw
  have h := (convex_closedBall v 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) hl hw' (mem_closedBall_self zero_le_one)
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
  have hdiff : f v - f w ≤ f v / 2 :=
    (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq he))
  linarith only [hdiff]

private theorem ball_moment {n : ℕ} (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => bracket x ^ n * f x))
    {v : Velocity} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : ∀ x ∈ closedBall v r, f v / 2 ≤ f x) :
    r ^ 3 * (π * 4 / 3) * ((bracket v / 2) ^ n * (f v / 2)) ≤
      ∫ x, bracket x ^ n * f x := by
  have hb : volume.real (closedBall v r) = r ^ 3 * (π * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3)]
  have h0 : ∀ᵐ x ∂volume, 0 ≤ bracket x ^ n * f x :=
    ae_of_all _ fun x => mul_nonneg (pow_nonneg (bracket_pos x).le _) (hn x)
  refine le_trans ?_ (setIntegral_le_integral (s := closedBall v r) hi h0)
  rw [← hb, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall v r).measure_ne_top)
    hi.integrableOn measurableSet_closedBall ?_
  intro w hw
  have hbr : bracket v / 2 ≤ bracket w := by
    have hdist := mem_closedBall.mp hw
    rw [dist_comm, dist_eq_norm] at hdist
    linarith only [bracket_le_dist_add v w, hdist, hr', bracket_ge_one w]
  exact mul_le_mul (pow_le_pow_left₀ (half_pos (bracket_pos v)).le hbr _)
    (hf w hw) (div_nonneg (hn v) zero_le_two) (pow_nonneg (bracket_pos w).le _)

/-- The pointwise fourth-power estimate before relaxing the weight. -/
theorem fourth_power (k : ℕ) (hG : 0 < G) (hB : 0 < B) (hb : 8 * G ≤ B)
    (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ B)
    (hd : Differentiable ℝ f) (hg : ∀ w, ‖gradient f w‖ ≤ G * bracket w ^ 3)
    (hi : Integrable (fun x => bracket x ^ (k + 9) * f x)) (v : Velocity) :
    (π * 4 / 3 / ((2 * B) ^ 3 * 2 ^ (k + 9 + 1))) * (f v ^ 4 * bracket v ^ k) ≤
      ∫ x, bracket x ^ (k + 9) * f x := by
  let r := f v / (2 * B * bracket v ^ 3)
  have hv := bracket_pos v
  have hr : 0 ≤ r := div_nonneg (hn v) (by positivity)
  have hr' : r ≤ 1 := by
    unfold r
    rw [div_le_one (by positivity : 0 < 2 * B * bracket v ^ 3)]
    refine (hu v).trans ?_
    linarith only [le_mul_of_one_le_right (mul_pos zero_lt_two hB).le
      (one_le_pow₀ (n := 3) (bracket_ge_one v)),hB]
  have he : B * bracket v ^ 3 * r = f v / 2 := by unfold r; field_simp
  refine le_trans (le_of_eq ?_) (ball_moment hn hi hr hr' (half_value hG hB hb hd hg hr' he))
  unfold r
  rw [pow_add (2 : ℝ) k 10, pow_add (bracket v / 2) k 9, div_pow (bracket v) 2 k]
  field_simp

end MomentQuadratic

/-- A uniform polynomial envelope for every density with the stated
absolute gradient and moment bounds. No normalization is needed. -/
theorem decay_of_cubic_gradient (k : ℕ) (hK : 0 < K) (hG : 0 < G) (hM : 0 < M) :
    ∃ P > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ v, 0 ≤ f v) → (∀ v, f v ≤ K) →
      Differentiable ℝ f → (∀ v, ‖gradient f v‖ ≤ G * bracket v ^ 3) →
      Integrable (fun v => bracket v ^ (k + 9) * f v) → (∫ v, bracket v ^ (k + 9) * f v) ≤ M →
      ∀ v, f v ≤ P / bracket v ^ ((k : ℝ) / 4) := by
  let B := 1 + K + 8 * G
  let c := π * 4 / 3 / ((2 * B) ^ 3 * 2 ^ (k + 9 + 1))
  have hB : 0 < B := by unfold B; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨√(√(M / c)), by positivity, ?_⟩
  intro f hn hu hd hg hi hm v
  have hK' : K ≤ B := by unfold B; linarith
  have hG' : 8 * G ≤ B := by unfold B; linarith
  have h := (MomentQuadratic.fourth_power k hG hB hG' hn
    (fun x => (hu x).trans hK') hd hg hi v).trans hm
  have hv := bracket_pos v
  have hx := hn v
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hv _), Real.le_sqrt (by positivity) (by positivity),
    Real.le_sqrt (sq_nonneg _) (by positivity), le_div_iff₀' hc]
  rw [← pow_mul, show 2 * 2 = (4 : ℕ) by decide, mul_pow, ← Real.rpow_mul_natCast hv.le,
    show (k : ℝ) / 4 * ↑(4 : ℕ) = k by norm_num, Real.rpow_natCast]
  exact h

end FengWangKac
