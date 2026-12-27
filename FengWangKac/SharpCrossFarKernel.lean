import FengWangKac.SharpCrossKernel
import FengWangKac.SharpBalanceMarginal

/-! # Moving the far-field velocity derivative onto the reference and the kernel -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open DualFlux

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

def farInput (d : ℝ) (s : Velocity → ℝ) (φ : Velocity → Velocity)
    (v p w : Velocity) :=
  far d v w * ⟪p,coulomb (v-w) (φ w)⟫_ℝ * s w

def farKernel (d : ℝ) (f : Velocity → ℝ) (v p w : Velocity) :=
  far d v w * (⟪logGradient f w,coulomb (v-w) p⟫_ℝ + 2*coulombScalar p (v-w))

def kernelCost (d G : ℝ) := G/d + 2/d^2

theorem kernel_measurable (h : FluxBounds f G H) (d : ℝ) (v p : Velocity) :
    Measurable (farKernel d f v p) := by
  have hz : Continuous (fun w : Velocity => v-w) := continuous_const.sub continuous_id
  have hb : Measurable (fun w => coulombScalar p (v-w)) :=
    (hz.inner (continuous_const (y := p))).measurable.div (hz.norm.pow 3).measurable
  have hx := measurable_coulomb.comp (hz.measurable.prodMk (measurable_const (a := p)))
  have hu : Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  have hi := hu.measurable.comp (h.diff.continuous.measurable.prodMk hx)
  have hd := (away_smooth d).continuous.measurable.comp (hz.norm.pow 2).measurable
  simpa only [Function.comp_def,farKernel,far] using
    hd.mul (hi.add ((measurable_const (a := (2:ℝ))).mul hb))

theorem kernel_le (h : FluxBounds f G H) (hd : 0 < d) (v p w : Velocity) :
    ‖farKernel d f v p w‖ ≤ kernelCost d G * ‖p‖ * bracket w^1 := by
  have hG := h.gradient_nonneg
  have hw := bracket_pos w
  rw [farKernel,kernelCost,pow_one]
  rcases le_total ‖v-w‖ d with hu|hu
  · rw [far_zero hd hu,zero_mul,norm_zero]; positivity
  have hz := hd.trans_le hu
  have ha : ‖coulombScalar p (v-w)‖ ≤ ‖p‖/d^2 := by
    rw [coulombScalar,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hz 3)]
    calc
      _ ≤ ‖v-w‖*‖p‖/‖v-w‖^3 :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)
      _ = ‖p‖/‖v-w‖^2 := by field_simp
      _ ≤ _ := by gcongr
  rw [norm_mul,Real.norm_of_nonneg (far_mem d v w).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (far_mem d v w).2).trans
    ((norm_add_le _ _).trans ?_)
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hc := (norm_coulomb_le (v-w) p).trans (div_le_div_of_nonneg_left (norm_nonneg p) hd hu)
  refine (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul (h.gradient w) hc
    (norm_nonneg _) (by positivity))) (mul_le_mul_of_nonneg_left ha zero_le_two)).trans ?_
  exact (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (bracket_ge_one w))).trans_eq
    (by ring)

theorem far_column_identity (hg : Differentiable ℝ g) (hf : Differentiable ℝ f)
    (ht : ∀ v, 0 ≤ g v) (hp : ∀ v, 0 < f v) (d : ℝ) (v p w : Velocity) :
    far d v w * (fderiv ℝ (g-f) w (coulomb (v-w) p) + 2*coulombScalar p (v-w) * (g-f) w) =
      farInput d (g+f) (First.phi g f) v p w + farKernel d f v p w * (g w-f w) := by
  have he (b : Velocity → ℝ) : fderiv ℝ b w (coulomb (v-w) p) = ⟪gradient b w,coulomb (v-w) p⟫_ℝ := by
    rw [gradient,InnerProductSpace.toDual_symm_apply]
  have hw := sub_eq_iff_eq_add.mp (Balance.shifted_gradient hg hf ht hp w)
  rw [fderiv_sub (hg w) (hf w),ContinuousLinearMap.sub_apply,he,he,hw,
    gradient_eq_density_smul_logGradient hf hp,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,farInput,farKernel,Pi.add_apply,Pi.sub_apply,
    coulomb_symmetric (v-w) p,real_inner_comm (First.phi g f w)]
  ring

end FengWangKac.Sharp.Cross
