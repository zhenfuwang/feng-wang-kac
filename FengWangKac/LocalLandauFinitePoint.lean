import FengWangKac.FluxMean
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Local control of a high point

Assume a gradient estimate on a ball of radius d around the point.
A smaller ball carries a definite fraction of the central height.
The Hardy estimate and any moment of order at least fifteen then
control the height multiplied by the tenth power of d.
-/

noncomputable section
open MeasureTheory Real Metric

namespace FengWangKac.FiniteCeiling

variable {f : Velocity → ℝ} {G K M I r d : ℝ} {v : Velocity} {k : ℕ}

private theorem ball_floor (hG : 0 < G) (hK : 0 < K)
    (hd : Differentiable ℝ f)
    (hd' : 0 < d) (hd₁ : d ≤ 1) (hg : ∀ w ∈ closedBall v d, ‖gradient f w‖ ≤ G * (1/d) * K * √K * bracket w ^ 3)
    (hr : r ≤ d) (he : (8 * G * (1/d) * K * √K * bracket v ^ 3) * r ≤ K / 2048)
    (hv : K / 1024 ≤ f v) (w : Velocity) (hw : w ∈ closedBall v r) : K / 2048 ≤ f w := by
  have hv' := bracket_pos v
  have hl (x : Velocity) (hx : x ∈ closedBall v d) :
      ‖fderiv ℝ f x‖ ≤ 8 * G * (1/d) * K * √K * bracket v ^ 3 := by
    have hnorm : ‖fderiv ℝ f x‖ = ‖gradient f x‖ := by simp [gradient]
    rw [hnorm]
    have hbr : bracket x ≤ 2 * bracket v := by
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [two_mul]
      exact (bracket_le_dist_add x v).trans (add_le_add (hx.trans (hd₁.trans (bracket_ge_one v))) le_rfl)
    refine (hg x hx).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (bracket_pos x).le hbr 3) (by positivity)).trans_eq ?_)
    ring
  have hw' := closedBall_subset_closedBall hr hw
  have h := (convex_closedBall v d).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) hl hw' (mem_closedBall_self hd'.le)
  rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
  have hdiff : f v - f w ≤ K / 2048 :=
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
    (hf : ∀ w ∈ closedBall v r, K / 2048 ≤ f w) :
    r ^ 3 * (π * 4 / 3) * ((r ^ 2)⁻¹ * (K / 2048)) ≤ ∫ w, (‖w-v‖ ^ 2)⁻¹ * f w := by
  refine ball_bound hi (fun w => mul_nonneg (by positivity) (hn w)) hr (v := v) ?_
  intro w hw hne
  rw [mem_closedBall, dist_eq_norm] at hw
  have hw' : 0 < ‖w-v‖ ^ 2 := pow_pos (norm_sub_pos_iff.mpr hne.symm) _
  exact mul_le_mul ((inv_le_inv₀ (by positivity) hw').mpr
    (pow_le_pow_left₀ (norm_nonneg _) hw _)) (hf w hw) (by positivity) (by positivity)

private theorem ball_moment (hn : ∀ w, 0 ≤ f w) (hK : 0 < K) (hk : 15 ≤ k)
    (hi : Integrable (fun w => bracket w ^ k * f w))
    (hr : 0 < r) (hr' : r ≤ 1) (hf : ∀ w ∈ closedBall v r, K / 2048 ≤ f w) :
    r ^ 3 * (π * 4 / 3) * ((bracket v / 2) ^ 15 * (K / 2048)) ≤ ∫ w, bracket w ^ k * f w := by
  refine ball_bound hi (fun w => mul_nonneg (pow_nonneg (bracket_pos _).le _) (hn w))
    hr (v := v) ?_
  intro w hw _
  have hbr : bracket v / 2 ≤ bracket w := by
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
    linarith only [bracket_le_dist_add v w, hw, hr', bracket_ge_one w]
  exact mul_le_mul ((pow_le_pow_left₀ (half_pos (bracket_pos v)).le hbr 15).trans
    (pow_le_pow_right₀ (bracket_ge_one w) hk)) (hf w hw) (by positivity)
    (pow_nonneg (bracket_pos w).le _)

private theorem bounds_at_point {s D b : ℝ} (hD : 0 < D) (_hd : 0 < d) (hb : 0 < b)
    (hs : 0 < s) (hsq : s ^ 2 = K) (he : r = d / (D * s * b ^ 3))
    (h₁ : r ^ 3 * (π * 4 / 3) * ((r ^ 2)⁻¹ * (K / 2048)) ≤ I)
    (h₂ : r ^ 3 * (π * 4 / 3) * ((b / 2) ^ 15 * (K / 2048)) ≤ M) :
    s * d ≤ (1536 * D * I / π) * b ^ 3 ∧
      b ^ 6 * d ^ 3 ≤ (1536 * D ^ 3 * 2 ^ 15 * M / π) * s := by
  rw [he, ← hsq] at h₁ h₂
  constructor
  · field_simp at h₁ ⊢
    linarith only [h₁]
  · field_simp at h₂ ⊢
    linarith only [h₂]

theorem high_point (hG : 0 < G) (hM : 0 < M) (hI : 0 < I) :
    ∃ A > (0:ℝ), ∀ K : ℝ, 1 ≤ K → ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ f : Velocity → ℝ,
      (∀ x, 0 ≤ f x) → Differentiable ℝ f →
      ∀ {k : ℕ}, 15 ≤ k → Integrable (fun w => bracket w ^ k * f w) →
      (∫ w, bracket w ^ k * f w) ≤ M →
      ∀ v, K / 1024 ≤ f v →
      (∀ w ∈ closedBall v d, ‖gradient f w‖ ≤ G * (1/d) * K * √K * bracket w ^ 3) →
      Integrable (fun w => (‖w-v‖ ^ 2)⁻¹ * f w) →
      (∫ w, (‖w-v‖ ^ 2)⁻¹ * f w) ≤ I → K * d ^ 10 ≤ A := by
  let D := 1 + 16384 * G
  let H := 1536 * D * I / π
  let J := 1536 * D ^ 3 * 2 ^ 15 * M / π
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD' := zero_lt_one.trans_le hD
  have hH : 0 < H := by unfold H; positivity
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨(H^2 * J)^2, by positivity, ?_⟩
  intro K hK d hd hd' f hn hdiff k hk hi hm v hv hg hj hI'
  let r := d / (D * √K * bracket v ^ 3)
  have hK' := zero_lt_one.trans_le hK
  have hb := bracket_pos v
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ d := by
    refine div_le_self hd.le ?_
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hD (Real.one_le_sqrt.mpr hK)) (one_le_pow₀ (bracket_ge_one v))
  have he : (8 * G * (1/d) * K * √K * bracket v ^ 3) * r ≤ K / 2048 := by
    unfold r
    field_simp
    unfold D
    linarith
  have hf := ball_floor hG hK' hdiff hd hd' hg hr' he hv
  have h₁ := (ball_hardy hn hK' hj hr hf).trans hI'
  have h₂ := (ball_moment hn hK' hk hi hr (hr'.trans hd') hf).trans hm
  obtain ⟨h₃,h₄⟩ := bounds_at_point hD' hd hb (sqrt_pos.mpr hK') (sq_sqrt hK'.le) rfl h₁ h₂
  have hx : √K * d ^ 5 ≤ H^2 * J := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hK')
    calc
      _ = (√K * d)^2 * d^3 := by ring
      _ ≤ (H * bracket v^3)^2 * d^3 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity)
      _ = H^2 * (bracket v ^ 6 * d ^ 3) := by ring
      _ ≤ H^2 * (J * √K) := mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
      _ = _ := by ring
  exact le_trans (le_of_eq (show K*d^10 = (√K * d^5)^2 by
    rw [mul_pow,sq_sqrt hK'.le]; ring)) (pow_le_pow_left₀ (by positivity) hx _)

end FengWangKac.FiniteCeiling
