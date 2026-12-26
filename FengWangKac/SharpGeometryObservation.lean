import FengWangKac.SharpGeometryRayleigh
import FengWangKac.SharpGeometrySlab

/-!
# Reduction to a scalar singularity

A unit affine function can have very small slope. Its constant part then
prevents small values until the velocity is large. The Japanese bracket
absorbs the resulting loss uniformly in the direction of the affine form.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Sharp.Geometry

private theorem normal {q : AffineMode} (hq : 1/2 ≤ ‖q‖) :
    ∃ (u : Velocity) (s : ℝ), ‖u‖ = 1 ∧ ∀ v : Velocity,
      min |⟪v,u⟫_ℝ + s| 1 ≤ 8 * bracket v * |⟪frame v,q⟫_ℝ| := by
  have hn : 1/2 ≤ ‖q.fst‖ + |q.snd| := by
    refine hq.trans (le_of_sq_le_sq ?_ (by positivity))
    rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs]
    nlinarith [mul_nonneg (norm_nonneg q.fst) (abs_nonneg q.snd)]
  by_cases hf : q.fst = 0
  · refine ⟨EuclideanSpace.single 0 1,0,by simp,?_⟩
    intro v
    rw [frame_inner,hf,inner_zero_right,zero_add]
    rw [hf,norm_zero,zero_add] at hn
    exact (min_le_right _ _).trans (by nlinarith [bracket_ge_one v])
  let u := ‖q.fst‖⁻¹ • q.fst
  let s := ‖q.fst‖⁻¹ * q.snd
  have hp := norm_pos_iff.mpr hf
  refine ⟨u,s,?_,?_⟩
  · unfold u
    rw [norm_smul,
      Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  intro v
  let t := min |⟪v,u⟫_ℝ + s| 1
  have ht : 0 ≤ t := le_min (abs_nonneg _) zero_le_one
  have hb := bracket_ge_one v
  have hz : t * ‖q.fst‖ ≤ |⟪frame v,q⟫_ℝ| := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans_eq ?_
    unfold u s
    rw [real_inner_smul_right,← mul_add,abs_mul,abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div,div_mul_cancel₀ _ hp.ne',frame_inner]
  have ha : |q.snd| ≤ |⟪frame v,q⟫_ℝ| + ‖v‖ * ‖q.fst‖ := by
    refine le_trans ?_ (add_le_add_left (abs_real_inner_le_norm v q.fst) _)
    rw [frame_inner]
    simpa using abs_sub (⟪v,q.fst⟫_ℝ + q.snd) ⟪v,q.fst⟫_ℝ
  have ht' : t ≤ 1 := min_le_right _ _
  have h₁ : t * |⟪frame v,q⟫_ℝ| ≤ |⟪frame v,q⟫_ℝ| :=
    mul_le_of_le_one_left (abs_nonneg _) ht'
  have h₂ : t * ‖q.fst‖ * ‖v‖ ≤ |⟪frame v,q⟫_ℝ| * bracket v :=
    mul_le_mul hz (norm_le_bracket v) (norm_nonneg _) (abs_nonneg _)
  change t ≤ _
  linarith only [mul_le_mul_of_nonneg_left hn ht,mul_le_mul_of_nonneg_left ha ht,hz,h₁,h₂,
    mul_le_mul_of_nonneg_right hb (abs_nonneg ⟪frame v,q⟫_ℝ),abs_nonneg ⟪frame v,q⟫_ℝ]

private theorem slab_power {t : ℝ} (ht : t ≠ 0) :
    1 ≤ min |t| 1 * (1 + slab t) ^ 4 := by
  rcases lt_or_ge |t| 1 with h | h
  · have hp := abs_pos.mpr ht
    have he : slab t = |t| ^ (-(1:ℝ)/4) := Set.indicator_of_mem (show |t| ∈ Set.Iio 1 from h) _
    rw [min_eq_left h.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (slab_nonneg t) (le_add_of_nonneg_left zero_le_one) 4) hp.le)
    rw [he,← Real.rpow_mul_natCast hp.le,show -(1:ℝ)/4 * ↑(4:ℕ) = -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ hp.ne']
  rw [min_eq_right h,one_mul]
  exact one_le_pow₀ (le_add_of_nonneg_right (slab_nonneg t))

private theorem single_bound {q : AffineMode} {v : Velocity} {t : ℝ}
    (ht : t ≠ 0) (h : min |t| 1 ≤ 8 * bracket v * |⟪frame v,q⟫_ℝ|) :
    0 < observation q v ∧ observation q v ^ (-(1:ℝ)/8) ≤ 2 * bracket v * (1 + slab t) := by
  have hv := bracket_pos v
  have ha : 0 < |⟪frame v,q⟫_ℝ| := by
    have hg := (lt_min (abs_pos.mpr ht) zero_lt_one).trans_le h
    exact pos_of_mul_pos_right hg (by positivity)
  have hp : 0 < observation q v := mul_pos (weight_pos _) (sq_pos_of_ne_zero (abs_pos.mp ha))
  have hx := slab_nonneg t
  refine ⟨hp,le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) ?_⟩
  rw [← Real.rpow_mul_natCast hp.le,show -(1:ℝ)/8 * ↑(8:ℕ) = -1 by norm_num,
    Real.rpow_neg_one,inv_le_iff_one_le_mul₀ hp]
  have h' := (slab_power ht).trans (mul_le_mul_of_nonneg_right h (by positivity))
  have h₂ := one_le_pow₀ (n := 2) h'
  rw [mul_pow,mul_pow,sq_abs] at h₂
  rw [observation,weight,inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₃ : bracket v ^ 3 ≤ 4 * bracket v ^ 6 := by
    linarith [pow_le_pow_right₀ (bracket_ge_one v) (by decide : 3 ≤ 6),
      pow_nonneg hv.le 6]
  rw [one_mul]
  refine h₃.trans ((le_mul_of_one_le_right (by positivity) h₂).trans_eq ?_)
  ring

/-- Pointwise reduction away from one hyperplane. -/
theorem single_majorant {q : AffineMode} (hq : 1/2 ≤ ‖q‖) :
    ∃ (u : Velocity) (s : ℝ), ‖u‖ = 1 ∧ ∀ v : Velocity, ⟪v,u⟫_ℝ + s ≠ 0 →
      0 < observation q v ∧ observation q v ^ (-(1:ℝ)/8) ≤
        2 * bracket v * (1 + slab (⟪v,u⟫_ℝ + s)) := by
  obtain ⟨u,s,hu,hs⟩ := normal hq
  exact ⟨u,s,hu,fun v h => single_bound h (hs v)⟩

end FengWangKac.Sharp.Geometry
