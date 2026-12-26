import FengWangKac.SharpCommonKernel
import FengWangKac.SharpSmoothRatios

/-! # Cancellation against constant functions in higher derivatives -/

noncomputable section
open MeasureTheory Real Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein Bernstein

variable {g f : Velocity → ℝ} {h G H : ℝ} {I : Word}

theorem partial_const (hI : I ≠ []) (a : ℝ) :
    partialD I (fun _ => a) = 0 := by
  induction I with
  | nil => exact (hI rfl).elim
  | cons i I ih =>
    rw [cons]
    by_cases hh : I = []
    · subst I
      funext v
      simp [D]
    rw [ih hh]
    funext v
    simp [D]

def kernelNorm (I : Word) := ∫ y, |partialD I kernel y|

theorem kernelNorm_nonneg (I : Word) : 0 ≤ kernelNorm I :=
  integral_nonneg fun _ => abs_nonneg _

theorem smooth_partial_le (hg : Continuous g) (hh : 0 < h) (hI : I ≠ [])
    (v : Velocity) (A : ℝ) (hb : ∀ y, ‖y‖ ≤ 1 → |g (v-h • y)-g v| ≤ A) :
    |partialD I (Sharp.smooth h g) v| ≤ h⁻¹ ^ I.length * (kernelNorm I * A) := by
  let K := partialD I kernel
  have hK : Continuous K := (HigherBernstein.smooth kernel_smooth I).continuous
  have hc : HasCompactSupport K := kernel_compact_partial I
  have h₀ : average K h (fun _ => g v) v = 0 := by
    have he := congrFun (smooth_partial (continuous_const (y := g v)) hh I) v
    rw [show Sharp.smooth h (fun _ => g v) = fun _ => g v from funext (smooth_const h _),
      partial_const hI] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  rw [smooth_partial hg hh I,abs_mul,abs_of_pos (by positivity : 0 < h⁻¹ ^ I.length)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change |average K h g v| ≤ _
  rw [← sub_zero (average K h g v),← h₀,average,average,
    ← integral_sub (average_int hK hc hg h v) (average_int hK hc (continuous_const (y := g v)) h v),
    kernelNorm,← integral_mul_const,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hK.integrable_of_hasCompactSupport hc).abs.mul_const A) ?_
  filter_upwards with y
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  by_cases hy : K y = 0
  · simp [show partialD I kernel y = 0 from hy,hy]
  exact mul_le_mul_of_nonneg_left (hb y (kernel_support_partial I y hy)) (abs_nonneg _)

theorem density_partial (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hh : 0 < h) (hh' : h ≤ 1) (hI : I ≠ [])
    (i : Fin 3) (v : Velocity) :
    |partialD (I ++ [i]) (Sharp.smooth h f) v| ≤
      h⁻¹ ^ I.length * (kernelNorm I * (curvatureMajorant f G H h v * h)) := by
  have hc := density_contDiff hd hp hb
  have he : partialD [i] (Sharp.smooth h f) = Sharp.smooth h (partialD [i] f) :=
    funext fun v => smooth_derivative hc hh v (basis i)
  have hi : Continuous (partialD [i] f) :=
    (hc.continuous_fderiv le_rfl).clm_apply continuous_const
  rw [Ordered.derivative_append,he]
  refine smooth_partial_le hi hh hI v _ fun y hy => ?_
  have hx := gradient_near hd hp hb hh hh' (v := v) (w := v - h • y)
    (by rw [mem_closedBall,dist_eq_norm]; exact shift_le hh _ _ hy)
  change |D (basis i) f (v-h • y) - D (basis i) f v| ≤ _
  rw [← gradient_inner,← gradient_inner,← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (by rw [norm_basis,mul_one]; exact hx)

end FengWangKac.Sharp.Common
