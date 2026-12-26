import FengWangKac.MomentNearTrace
import FengWangKac.MomentNearCutoff

/-!
# The two integrations by parts in the truncated moment

For a fixed partner y, differentiate a scalar test against the
column a(y-x)y. The moment factor occurs on the differentiated side
once and on the fixed side once. The difference recovers the
directed action minus its score representation.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ}

def column (f : Velocity → ℝ) (y x : Velocity) :=
  ⟪y,coulomb (y-x) (logGradient f x)⟫_ℝ + 2 * coulombScalar y (y-x)

def bridge (n : ℕ) (f : Velocity → ℝ) (v w : Velocity) :=
  fluxCutoff 2 (v-w) * bracket v ^ (n+2) * column f v w

theorem column_trace (hd : ContDiff ℝ 1 f) (hp : ∀ v, 0 < f v)
    {g : Velocity → ℝ} (hg : ContDiff ℝ 1 g) (y : Velocity) :
    (∫ x, fluxCutoff 2 (y-x) *
      (fderiv ℝ g x (coulomb (y-x) y) + g x * column f y x) * f x) = 0 := by
  let T (x : Velocity) := shifted y x * (g x * f x)
  have hT : ContDiff ℝ 1 T := (shifted_smooth y).mul (hg.mul hd)
  have hk : HasCompactSupport T := (shifted_compact y).mul_right
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (compact_trace hT hk y y)
  let u := coulomb (y-x) y
  have he : fderiv ℝ f x u = f x * ⟪y,coulomb (y-x) (logGradient f x)⟫_ℝ := by
    have h₁ : ⟪gradient f x,u⟫_ℝ = fderiv ℝ f x u := by rw [gradient,toDual_symm_apply]
    rw [← h₁,gradient_eq_density_smul_logGradient (hd.differentiable le_rfl) hp,
      real_inner_smul_left,coulomb_symmetric,real_inner_comm]
  unfold T
  rw [fderiv_fun_mul ((shifted_smooth y).differentiable le_rfl x)
    ((hg.mul hd).differentiable le_rfl x),
    fderiv_fun_mul (hg.differentiable le_rfl x) (hd.differentiable le_rfl x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,shifted_zero]
  unfold u at he
  rw [he,shifted,cutoff_swap x y,column]
  ring

private theorem column_swap (f : Velocity → ℝ) (v w : Velocity) :
    column f w v - column f v w =
      ⟪v,coulomb (v-w) (logGradient f v - logGradient f w)⟫_ℝ +
        2 / ‖v-w‖ - 4 * coulombScalar v (v-w) := by
  obtain ⟨A,hA⟩ := coulomb_linearMap_apply (v-w)
  have h₁ : ⟪w,coulomb (w-v) (logGradient f v)⟫_ℝ =
      ⟪v,coulomb (v-w) (logGradient f v)⟫_ℝ := by
    rw [coulomb_swap w v,coulomb_symmetric,← coulomb_shift,coulomb_symmetric]
  have h₂ : coulombScalar w (w-v) + coulombScalar v (v-w) = 1 / ‖v-w‖ := by
    by_cases h : v = w
    · simp [h,coulombScalar]
    have h := norm_sub_pos_iff.mpr h
    rw [coulombScalar,coulombScalar,← neg_sub v w,norm_neg,inner_neg_left,
      ← add_div,neg_add_eq_sub,← inner_sub_right,real_inner_self_eq_norm_sq]
    field_simp
  rw [column,column,h₁,← hA (logGradient f v - _),map_sub,hA,hA,inner_sub_right]
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]

theorem first_column (n : ℕ) (f : Velocity → ℝ) (v w : Velocity) :
    nearDirected n v w - nearScore n f v w + bridge n f v w =
      fluxCutoff 2 (w-v) * (fderiv ℝ (power (n+2)) v (coulomb (w-v) w) +
        power (n+2) v * column f w v) := by
  rw [nearDirected,nearScore,bridge,directed_eq,power_first,power,
    cutoff_swap w v,coulomb_swap w v,← coulomb_shift,
    show column f w v = _ from (sub_eq_iff_eq_add.mp (column_swap f v w))]
  ring

theorem first_zero (n : ℕ) (hd : ContDiff ℝ 1 f) (hp : ∀ v, 0 < f v) (w : Velocity) :
    (∫ v, (nearDirected n v w - nearScore n f v w + bridge n f v w) * f v) = 0 := by
  simp_rw [first_column]
  exact column_trace hd hp ((power_smooth _).of_le (by simp)) w

theorem second_zero (n : ℕ) (hd : ContDiff ℝ 1 f) (hp : ∀ v, 0 < f v) (v : Velocity) :
    (∫ w, bridge n f v w * f w) = 0 := by
  have h := column_trace hd hp (contDiff_const (c := bracket v ^ (n+2))) v
  have hz (x : Velocity) : fderiv ℝ (fun _ : Velocity => bracket v ^ (n+2)) x = 0 :=
    (hasFDerivAt_const (bracket v ^ (n+2)) x).fderiv
  simpa only [hz,ContinuousLinearMap.zero_apply,zero_add,bridge,mul_assoc] using h

end FengWangKac.MomentGrowth
