import FengWangKac.LateFloorGradient

/-!
# A moving seed for a parabolic lower barrier

Mass and energy yield a point of definite density within distance
three of the origin. A positive-time gradient estimate then provides
a whole ball with a lower bound. The center may depend on the solution
and the time. Its allowed range, the radius and the bound are uniform.
-/

noncomputable section
open MeasureTheory Real Metric

namespace FengWangKac
namespace LateFloor

def seed := maxwellianScale⁻¹ * exp (-(1/2:ℝ)*3^2) / 4

theorem seed_pos : 0 < seed := by
  have := maxwellianScale_pos
  unfold seed
  positivity

theorem seed_point {f : Velocity → ℝ} (hp : PositiveDensity f)
    (he : (∫ x, ‖x‖^2 * f x) = 3) :
    ∃ y : Velocity, ‖y‖ ≤ 3 ∧ 2*seed ≤ f y := by
  by_contra! h
  have hM := (Integrable.of_integral_ne_zero
    (integral_maxwellian.trans_ne one_ne_zero)).div_const 2
  have hE := (Integrable.of_integral_ne_zero (he.trans_ne (by norm_num))).div_const 9
  have hb : ∀ v, f v ≤ maxwellian v/2 + ‖v‖^2 * f v / 9 := by
    intro v
    have hv := hp.pos v
    rcases le_total ‖v‖ 3 with hs|hl
    · refine (h v hs).le.trans (le_add_of_le_of_nonneg ?_ (by positivity))
      rw [seed,maxwellian,show ∀ b : ℝ, 2*(b/4) = b/2 by intro b; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by nlinarith [norm_nonneg v]))
        (inv_pos.mpr maxwellianScale_pos).le) zero_le_two
    · refine le_add_of_nonneg_of_le (half_pos (maxwellian_pos v)).le ?_
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 9),mul_comm (f v)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hv.le
  have hi := integral_mono hp.integrable (hM.add'' hE) hb
  rw [hp.mass,integral_add hM hE,integral_div,integral_div,he,integral_maxwellian] at hi
  norm_num at hi

theorem seed_ball {B : ℝ} (hB : 0 < B) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ f : Velocity → ℝ, PositiveDensity f →
      (∫ x, ‖x‖^2 * f x) = 3 → Differentiable ℝ f →
      (∀ v, ‖gradient f v‖ ≤ B * bracket v^12) →
      ∃ y, ‖y‖ ≤ 3 ∧ ∀ x, ‖x-y‖ ≤ r → seed ≤ f x := by
  let D := B*5^12
  let r := min 1 (seed/D)
  have hD : 0 < D := by unfold D; positivity
  have hr : 0 < r := lt_min zero_lt_one (div_pos seed_pos hD)
  have hr' : r ≤ 1 := min_le_left _ _
  refine ⟨r,hr,hr',?_⟩
  intro f hp he hd hg
  obtain ⟨y,hy,hm⟩ := seed_point hp he
  have hG (w) (hw : w ∈ closedBall y r) : ‖fderiv ℝ f w‖ ≤ D := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have hb : bracket y ≤ 4 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [bracket_sq]
      nlinarith [norm_nonneg y]
    have hx : bracket w ≤ 5 := by linarith only [bracket_le_dist_add w y,hw,hr',hb]
    rw [← show ‖gradient f w‖ = ‖fderiv ℝ f w‖ by simp [gradient]]
    exact (hg w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos w).le hx 12) hB.le)
  refine ⟨y,hy,fun x hx => ?_⟩
  have hdif := (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hd w) hG (x := x) (y := y)
      (by rwa [mem_closedBall,dist_eq_norm]) (mem_closedBall_self hr.le)
  rw [norm_sub_rev y x, Real.norm_eq_abs] at hdif
  have hsmall := (le_div_iff₀' hD).mp (show r ≤ seed / D from min_le_right _ _)
  linarith only [hm,le_abs_self (f y - f x),hdif,mul_le_mul_of_nonneg_left hx hD.le,hsmall]

end LateFloor

theorem LocalLandauInputs.positive_time_ball {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ {a : InitialBounds}, a.L₀ = L →
      ∀ u, LocalLandauInputs a u → ∀ t, τ ≤ t →
      ∃ y, ‖y‖ ≤ 3 ∧ ∀ x, ‖x-y‖ ≤ r → LateFloor.seed ≤ u t x := by
  obtain ⟨B,hB,hg⟩ := weighted_gradient_of_initial_upper hL hτ
  obtain ⟨r,hr,hr',hb⟩ := LateFloor.seed_ball hB
  refine ⟨r,hr,hr',?_⟩
  intro a ha u h t ht
  have ht' := hτ.le.trans ht
  exact hb (u t) (h.positiveDensity t ht') (h.energy t ht')
    (h.differentiable_nonneg_time t ht') (hg ha u h t ht)

end FengWangKac
