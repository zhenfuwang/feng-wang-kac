import FengWangKac.SharpSmoothShift

/-!
# Taylor cancellation of the linear correction

Evenness of the kernel makes the first-order term vanish. The forward
and reverse density errors share the same upper bound with a single
exponential in the velocity bracket.
-/

noncomputable section
open MeasureTheory Real Filter Set InnerProductSpace Metric
open scoped Topology ContDiff InnerProductSpace

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {h G H : ℝ}

theorem smooth_near (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    f v / shiftFactor G h v ≤ smooth h f v ∧ smooth h f v ≤ f v * shiftFactor G h v := by
  apply smooth_bounds hd.continuous h v
  intro y hy
  exact density_near hd hp hb hh hh' (by rw [mem_closedBall,dist_eq_norm]; exact shift_le hh _ _ hy)

theorem smooth_linear (h : ℝ) (v p : Velocity) :
    smooth h (fun w => ⟪p,w-v⟫_ℝ) v = 0 := by
  let J := fun y : Velocity => kernel y * ⟪p, v - h • y - v⟫_ℝ
  have he : (fun y => J (-y)) = fun y => -J y := by
    funext y
    unfold J
    rw [kernel_even,sub_right_comm v (h • (-y)),sub_right_comm v (h • y)]
    simp
  have hJ := integral_neg_eq_self J volume
  rw [he,integral_neg] at hJ
  change (∫ y, J y) = 0
  linarith

theorem smooth_error (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    |smooth h f v - f v| ≤ curvatureMajorant f G H h v * h ^ 2 := by
  let J := fun w => ⟪gradient f v,w-v⟫_ℝ
  have hc : Continuous J := continuous_const.inner (continuous_id.sub continuous_const)
  have he : smooth h (fun w => f w - J w) v = smooth h f v := by
    have hJ : smooth h J v = 0 := smooth_linear h v _
    unfold smooth at hJ ⊢
    simp_rw [smul_sub]
    rw [integral_sub (smooth_integrable hd.continuous h v) (smooth_integrable hc h v),hJ,sub_zero]
  rw [← he,← Real.norm_eq_abs]
  refine smooth_dist_le (hd.continuous.sub hc) h v _ _ fun y hy => ?_
  rw [Real.norm_eq_abs,sub_right_comm]
  exact density_taylor hd hp hb hh hh'
    (by rw [mem_closedBall,dist_eq_norm]; exact shift_le hh _ _ hy)

def ratioMajorant (G H h : ℝ) (v : Velocity) :=
  4 * (H+G^2) * bracket v ^ 2 * exp (4 * G * h * bracket v) * h ^ 2

theorem ratio_pointwise (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) (v : Velocity) :
    |smooth h f v / f v - 1| ≤ ratioMajorant G H h v ∧
    |f v / smooth h f v - 1| ≤ ratioMajorant G H h v := by
  have hs := smooth_error hd hp hb hh hh' v
  have hv := hp v
  have hx := bracket_pos v
  have hG := hb.gradient_nonneg
  have hH := hb.hessian_nonneg
  have ha := shiftFactor_pos G h v
  have hn := (smooth_near hd hp hb hh hh' v).1
  have hj := (div_le_iff₀ ha).mp hn
  have hρ := (div_pos hv ha).trans_le hn
  have he : exp (4 * G * h * bracket v) = shiftFactor G h v * shiftFactor G h v := by
    rw [shiftFactor,← exp_add]
    congr 1
    ring
  have hz : 1 ≤ shiftFactor G h v := one_le_exp (by positivity)
  constructor
  · rw [div_sub_one hv.ne',abs_div,abs_of_pos hv,div_le_iff₀ hv,ratioMajorant,he]
    unfold curvatureMajorant at hs
    refine hs.trans ?_
    exact (le_mul_of_one_le_right (by positivity) hz).trans_eq (by ring)
  · rw [div_sub_one hρ.ne',abs_div,abs_of_pos hρ,div_le_iff₀ hρ,abs_sub_comm,ratioMajorant,he]
    unfold curvatureMajorant at hs
    refine hs.trans ?_
    calc
      _ ≤ smooth h f v * shiftFactor G h v * shiftFactor G h v *
          (4 * (H+G^2) * bracket v ^ 2) * h ^ 2 := by gcongr
      _ = _ := by ring

end FengWangKac.Sharp
