import FengWangKac.SharpSmoothCalculus
import FengWangKac.LandauFluxEquivalence

/-!
# Divergence and mass under smoothing

The convolution commutes with spatial divergence on continuously
differentiable fields. It preserves the integral of every continuous
integrable signed function.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Sharp

variable {X Y : Velocity → Velocity} {f g : Velocity → ℝ} {h : ℝ}

theorem smooth_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : Velocity → E} (hu : Continuous u) (hw : Continuous w) (h : ℝ) (v : Velocity) :
    smooth h (fun z => u z - w z) v = smooth h u v - smooth h w v := by
  unfold smooth
  simp_rw [smul_sub]
  exact integral_sub (smooth_integrable hu h v) (smooth_integrable hw h v)

theorem smooth_sum {ι : Type} [Fintype ι] {φ : ι → Velocity → ℝ}
    (hc : ∀ i, Continuous (φ i)) (h : ℝ) (v : Velocity) :
    smooth h (fun w => ∑ i, φ i w) v = ∑ i, smooth h (φ i) v := by
  unfold smooth
  simp_rw [Finset.smul_sum]
  exact integral_finset_sum _ (fun i _ => smooth_integrable (hc i) h v)

theorem smooth_inner (hc : Continuous X) (h : ℝ) (p v : Velocity) :
    ⟪p,smooth h X v⟫_ℝ = smooth h (fun w => ⟪p,X w⟫_ℝ) v := by
  have he := ((innerSL ℝ p).integral_comp_comm (smooth_integrable hc h v)).symm
  change ⟪p,smooth h X v⟫_ℝ = ∫ y, ⟪p,kernel y • X (v-h • y)⟫_ℝ at he
  simpa only [smooth,real_inner_smul_right,smul_eq_mul] using he

theorem divergence_smooth (hc : ContDiff ℝ 1 X) (hh : 0 < h) (v : Velocity) :
    velocityDivergence (smooth h X) v = smooth h (velocityDivergence X) v := by
  let p := fun i : Fin 3 => (EuclideanSpace.single i 1 : Velocity)
  let g := fun i w => ⟪p i,X w⟫_ℝ
  have hg (i) : ContDiff ℝ 1 (g i) := contDiff_const.inner ℝ hc
  have hd (i) : Continuous (fun w => fderiv ℝ (g i) w (p i)) :=
    ((hg i).continuous_fderiv le_rfl).clm_apply continuous_const
  have he : velocityDivergence X = fun w => ∑ i, fderiv ℝ (g i) w (p i) :=
    funext fun w => velocityDivergence_components _ _
  rw [he,smooth_sum hd,velocityDivergence_components]
  refine sum_congr rfl fun i _ => ?_
  have hx : (fun w => ⟪p i,smooth h X w⟫_ℝ) = smooth h (g i) :=
    funext (smooth_inner hc.continuous h (p i))
  change fderiv ℝ (fun w => ⟪p i,smooth h X w⟫_ℝ) v (p i) = _
  rw [hx,smooth_derivative (hg i) hh]

theorem divergence_cont (hc : ContDiff ℝ 1 X) : Continuous (velocityDivergence X) := by
  let p := fun i : Fin 3 => (EuclideanSpace.single i 1 : Velocity)
  let g := fun i w => ⟪p i,X w⟫_ℝ
  have hg (i) : ContDiff ℝ 1 (g i) := contDiff_const.inner ℝ hc
  have he : velocityDivergence X = fun w => ∑ i, fderiv ℝ (g i) w (p i) :=
    funext fun w => velocityDivergence_components _ _
  rw [he]
  exact continuous_finset_sum _ fun i _ =>
    ((hg i).continuous_fderiv le_rfl).clm_apply continuous_const

theorem divergence_sub (hx : ContDiff ℝ 1 X) (hy : ContDiff ℝ 1 Y) (v : Velocity) :
    velocityDivergence (fun x => X x - Y x) v = velocityDivergence X v - velocityDivergence Y v := by
  rw [velocityDivergence_components,velocityDivergence_components,velocityDivergence_components,
    ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  let p := (EuclideanSpace.single i 1 : Velocity)
  have h₁ : DifferentiableAt ℝ (fun x => ⟪p,X x⟫_ℝ) v :=
    (contDiff_const.inner ℝ hx).differentiable le_rfl v
  have h₂ : DifferentiableAt ℝ (fun x => ⟪p,Y x⟫_ℝ) v :=
    (contDiff_const.inner ℝ hy).differentiable le_rfl v
  simp only [Bernstein.D,inner_sub_right]
  rw [fderiv_fun_sub h₁ h₂,ContinuousLinearMap.sub_apply]

theorem smooth_integral_signed (hc : Continuous f) (hi : Integrable f) (h : ℝ) :
    Integrable (smooth h f) ∧ (∫ v, smooth h f v) = ∫ v, f v := by
  let J := fun z : Velocity × Velocity => kernel z.1 * f (z.2 - h • z.1)
  have hJ : Continuous J := (kernel_smooth.continuous.comp continuous_fst).mul
    (hc.comp (continuous_snd.sub (continuous_const.smul continuous_fst)))
  have he (y : Velocity) : (∫ v, ‖f (v - h • y)‖) = ∫ v, ‖f v‖ :=
    integral_sub_right_eq_self (f := fun v => ‖f v‖) (h • y)
  have hj : Integrable J (volume.prod volume) := by
    refine (integrable_prod_iff hJ.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y => ?_,?_⟩
    · exact ((measurePreserving_sub_right volume (h • y)).integrable_comp_of_integrable hi).const_mul (kernel y)
    refine (kernel_integrable.mul_const (∫ v, ‖f v‖)).congr (ae_of_all _ fun y => ?_)
    simp only [J,norm_mul,Real.norm_of_nonneg (kernel_nonneg y),integral_const_mul,he]
  refine ⟨hj.integral_prod_right,?_⟩
  unfold smooth
  simp only [smul_eq_mul]
  rw [← integral_integral_swap hj]
  change (∫ y, ∫ v, kernel y * f (v - h • y)) = _
  simp_rw [integral_const_mul,integral_sub_right_eq_self (f := f)]
  rw [integral_mul_const,kernel_mass,one_mul]

end FengWangKac.Sharp
