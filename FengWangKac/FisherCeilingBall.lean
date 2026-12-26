import FengWangKac.FluxMean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Two estimates near a point of large density

A point at least half as high as the current density ceiling yields a
ball on which a quarter of this height persists. The inverse-square
integral at its center gives one bound on the radius. A polynomial
moment gives a second bound with a velocity weight.
-/

noncomputable section
open MeasureTheory Real Metric

namespace FengWangKac.FisherCeiling

variable {f : Velocity → ℝ} {G K M I r : ℝ} {v : Velocity} {k : ℕ}

private theorem ball_floor (hG : 0 < G) (hK : 0 < K)
    (hd : Differentiable ℝ f)
    (hg : ∀ w, ‖gradient f w‖ ≤ G * K * √K * bracket w ^ 3)
    (hr : r ≤ 1) (he : (8 * G * K * √K * bracket v ^ 3) * r ≤ K / 4)
    (hv : K / 2 ≤ f v) (w : Velocity) (hw : w ∈ closedBall v r) : K / 4 ≤ f w := by
  have hv' := bracket_pos v
  have hl (x : Velocity) (hx : x ∈ closedBall v 1) :
      ‖fderiv ℝ f x‖ ≤ 8 * G * K * √K * bracket v ^ 3 := by
    have hnorm : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by simp [gradient]
    rw [hnorm]
    have hbr : bracket x ≤ 2 * bracket v := by
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [two_mul]
      exact (bracket_le_dist_add x v).trans (add_le_add (hx.trans (bracket_ge_one v)) le_rfl)
    refine (hg x).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bracket_pos x).le hbr 3) (by positivity)).trans_eq ?_)
    ring
  have hw' := closedBall_subset_closedBall hr hw
  have h := (convex_closedBall v 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) hl hw' (mem_closedBall_self zero_le_one)
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
  have hdiff : f v - f w ≤ K / 4 :=
    (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans he))
  linarith only [hdiff, hv]

private theorem ball_bound {g : Velocity → ℝ} {d : ℝ} (hi : Integrable g)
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

private theorem ball_hardy (hn : ∀ w, 0 ≤ f w) (hK : 0 < K)
    (hi : Integrable (fun w => (‖w-v‖ ^ 2)⁻¹ * f w)) (hr : 0 < r)
    (hf : ∀ w ∈ closedBall v r, K / 4 ≤ f w) :
    r ^ 3 * (π * 4 / 3) * ((r ^ 2)⁻¹ * (K / 4)) ≤ ∫ w, (‖w-v‖ ^ 2)⁻¹ * f w := by
  refine ball_bound hi (fun w => mul_nonneg (by positivity) (hn w)) hr (v := v) ?_
  intro w hw hne
  rw [mem_closedBall, dist_eq_norm] at hw
  have hw' : 0 < ‖w-v‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hne.symm) _
  exact mul_le_mul ((inv_le_inv₀ (by positivity) hw').mpr
    (pow_le_pow_left₀ (norm_nonneg _) hw _)) (hf w hw) (by positivity) (by positivity)

private theorem ball_moment (hn : ∀ w, 0 ≤ f w) (hK : 0 < K) (hk : 13 ≤ k)
    (hi : Integrable (fun w => bracket w ^ k * f w))
    (hr : 0 < r) (hr' : r ≤ 1) (hf : ∀ w ∈ closedBall v r, K / 4 ≤ f w) :
    r ^ 3 * (π * 4 / 3) * ((bracket v / 2) ^ 13 * (K / 4)) ≤ ∫ w, bracket w ^ k * f w := by
  refine ball_bound hi (fun w => mul_nonneg (pow_nonneg (bracket_pos _).le _) (hn w))
    hr (v := v) ?_
  intro w hw _
  have hbr : bracket v / 2 ≤ bracket w := by
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
    linarith only [bracket_le_dist_add v w, hw, hr', bracket_ge_one w]
  exact mul_le_mul ((pow_le_pow_left₀ (half_pos (bracket_pos v)).le hbr 13).trans
    (pow_le_pow_right₀ (bracket_ge_one w) hk)) (hf w hw) (by positivity)
    (pow_nonneg (bracket_pos w).le _)

private theorem bounds_at_point {s d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    (hs : 0 < s) (hsq : s ^ 2 = K) (he : r = 1 / (d * s * b ^ 3))
    (h₁ : r ^ 3 * (π * 4 / 3) * ((r ^ 2)⁻¹ * (K / 4)) ≤ I)
    (h₂ : r ^ 3 * (π * 4 / 3) * ((b / 2) ^ 13 * (K / 4)) ≤ M) :
    s ≤ (3 * d * I / π) * b ^ 3 ∧ b ^ 4 ≤ (3 * d ^ 3 * 2 ^ 13 * M / π) * s := by
  rw [he, ← hsq] at h₁ h₂
  constructor
  · field_simp at h₁ ⊢
    linarith only [h₁]
  · field_simp at h₂ ⊢
    linarith only [h₂]

/-- A ceiling K admitting a point of height at least K/2 has a bound
independent of K. Any integral moment of order at least 13 suffices. -/
theorem half_ceiling (hG : 0 < G) (hM : 0 < M) (hI : 0 < I) :
    ∃ A > (0:ℝ), ∀ K : ℝ, 1 ≤ K → ∀ f : Velocity → ℝ,
      (∀ x, 0 ≤ f x) → Differentiable ℝ f →
      (∀ w, ‖gradient f w‖ ≤ G * K * √K * bracket w ^ 3) →
      ∀ {k : ℕ}, 13 ≤ k → Integrable (fun w => bracket w ^ k * f w) →
      (∫ w, bracket w ^ k * f w) ≤ M →
      ∀ v, K / 2 ≤ f v → Integrable (fun w => (‖w-v‖ ^ 2)⁻¹ * f w) →
      (∫ w, (‖w-v‖ ^ 2)⁻¹ * f w) ≤ I → K ≤ A := by
  let d := 1 + 32 * G
  let H := 3 * d * I / π
  let J := 3 * d ^ 3 * 2 ^ 13 * M / π
  have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  have hd' := zero_lt_one.trans_le hd
  have hH : 0 < H := by unfold H; positivity
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨(H * (J*H)^3)^2, by positivity, ?_⟩
  intro K hK f hn hdiff hg k hk hi hm v hv hj hI'
  let r := 1 / (d * √K * bracket v ^ 3)
  have hK' := zero_lt_one.trans_le hK
  have hb := bracket_pos v
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    refine div_le_self zero_le_one ?_
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hd (Real.one_le_sqrt.mpr hK)) (one_le_pow₀ (bracket_ge_one v))
  have he : (8 * G * K * √K * bracket v ^ 3) * r ≤ K / 4 := by
    unfold r
    field_simp
    unfold d
    linarith
  have hf := ball_floor hG hK' hdiff hg hr' he hv
  have h₁ := (ball_hardy hn hK' hj hr hf).trans hI'
  have h₂ := (ball_moment hn hK' hk hi hr hr' hf).trans hm
  obtain ⟨h₃,h₄⟩ := bounds_at_point hd' hb (sqrt_pos.mpr hK') (sq_sqrt hK'.le) rfl h₁ h₂
  have hx : bracket v ≤ J * H := by
    apply le_of_mul_le_mul_right _ (pow_pos hb 3)
    rw [mul_assoc J, ← pow_succ']
    exact h₄.trans (mul_le_mul_of_nonneg_left h₃ hJ.le)
  rw [← sq_sqrt hK'.le]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (h₃.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hx 3) hH.le)) _

end FengWangKac.FisherCeiling
