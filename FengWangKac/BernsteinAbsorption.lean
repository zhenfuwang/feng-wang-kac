import FengWangKac.BernsteinProduct

/-!
# Absorption at an interior maximum

The constants in Proposition 2.5 come from splitting the negative
quadratic term between the drift of the cutoff and ellipticity.
-/

noncomputable section
open Real Finset InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

theorem frameQuadratic_nonneg (σ : DiffusionFrame) (p : Velocity) :
    0 ≤ frameQuadratic σ p :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem drift_young {a Y W : ℝ} (ha : 0 < a) (hY : 1 ≤ Y) (hW : 1 ≤ W)
    (σ : DiffusionFrame) (p q : Velocity) :
    -(2 - 2 / W) * frameBilinear σ p q ≤
      a * frameQuadratic σ p / (4 * Y) + 4 * Y * frameQuadratic σ q / a := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hw : 0 < W := zero_lt_one.trans_le hW
  have he : -(2 : ℝ) * frameBilinear σ p q ≤
      a * frameQuadratic σ p / (4 * Y) + 4 * Y * frameQuadratic σ q / a := by
    simp only [frameBilinear, frameQuadratic, mul_sum, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    field_simp
    nlinarith only [sq_nonneg (a * ⟪p, σ k⟫_ℝ + 4 * Y * ⟪q, σ k⟫_ℝ)]
  rcases le_total (frameBilinear σ p q) 0 with hb | hb
  · exact le_trans (mul_le_mul_of_nonpos_right
      (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hw.le] :
        -(2 : ℝ) ≤ -(2 - 2 / W)) hb) he
  · have hn : 2 / W ≤ 2 := (div_le_iff₀ hw).mpr (by linarith)
    have hp := frameQuadratic_nonneg σ p
    have hq := frameQuadratic_nonneg σ q
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr hn)) hb) (by positivity)

private theorem large_psi {C z : ℝ} (hz : 0 < z) (hlarge : 4*C^2 + 4*C ≤ z) :
    C + C * √z - z ≤ -z / 2 := by
  nlinarith only [hlarge, sq_nonneg (√z - 2*C), sq_sqrt hz.le]

/-- At a spatial critical point the mixed second derivative is a
multiple of the cutoff energy, even if the diffusion is degenerate. -/
theorem bernstein_mixed {f g : Velocity → ℝ} {v : Velocity} (σ : DiffusionFrame)
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v)
    (ha : 0 < f v) (hm : gradient (fun x => f x * g x) v = 0) :
    frameBilinear σ (gradient f v) (gradient g v) =
      -(g v * frameQuadratic σ (gradient f v) / f v) := by
  have he := frameBilinear_gradient_mul hf hg σ (gradient f v)
  rw [hm, frameBilinear_self, show frameBilinear σ (gradient f v) 0 = 0 by
    simp [frameBilinear]] at he
  rw [← neg_div, eq_div_iff ha.ne']
  linarith only [he]

theorem bernstein_absorption_scaled {C W Y z a dt lap L : ℝ} (σ : DiffusionFrame)
    (p q : Velocity) (ha : 0 < a) (hY : 1 ≤ Y) (hW : 1 ≤ W) (hz : 0 < z)
    (hlarge : 4*C^2 + 4*C ≤ z)
    (hineq : L ≤ frameQuadratic σ p / Y * (C + C * √z - z))
    (hmax : 0 ≤ a * L + z * (dt - lap - (2 - 2 / W) * frameBilinear σ p q) -
      2 * (-(z * frameQuadratic σ q / a))) :
    a * frameQuadratic σ p / (4 * Y) ≤
      max dt 0 + |lap| + (2 + 4*Y) * frameQuadratic σ q / a := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hl := mul_le_mul_of_nonneg_left (hineq.trans
    (mul_le_mul_of_nonneg_left (large_psi hz hlarge)
      (div_nonneg (frameQuadratic_nonneg σ p) hy.le))) ha.le
  have hd := mul_le_mul_of_nonneg_left (drift_young ha hY hW σ p q) hz.le
  apply le_of_mul_le_mul_left _ hz
  simp only [div_eq_mul_inv, mul_inv_rev] at hd hmax hl ⊢
  linarith only [hl, hd, hmax, mul_le_mul_of_nonneg_left (le_max_left dt 0) hz.le,
    mul_le_mul_of_nonneg_left (neg_le_abs lap) hz.le]

theorem bernstein_absorption {C Y z a dt lap L : ℝ} (σ : DiffusionFrame)
    (p q : Velocity) (ha : 0 < a) (hY : 1 ≤ Y) (hz : 0 < z)
    (hlarge : 4*C^2 + 4*C ≤ z)
    (hineq : L ≤ frameQuadratic σ p / Y * (C + C * √z - z))
    (hmax : 0 ≤ a * L + z * (dt - lap - (2 - 2 / Y) * frameBilinear σ p q) -
      2 * (-(z * frameQuadratic σ q / a))) :
    a * frameQuadratic σ p / (4 * Y) ≤
      max dt 0 + |lap| + (2 + 4*Y) * frameQuadratic σ q / a :=
  bernstein_absorption_scaled σ p q ha hY hY hz hlarge hineq hmax

theorem bernstein_elliptic_bound {a z c Y D Q r E : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hy : 0 < Y) (hr : 0 < r) (hell : c / r * (Y * z) ≤ Q)
    (hQ : a * Q / (4 * Y) ≤ E) (hE : r * E ≤ D) : a * z ≤ 4 * D / c := by
  have h : a * (c / r * (Y * z)) / (4 * Y) ≤ E :=
    le_trans (by gcongr) hQ
  rw [show a * (c / r * (Y * z)) / (4 * Y) = a * z * c / (4 * r) by field_simp] at h
  rw [div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ hc]
  linarith only [h, hE]

end FengWangKac
