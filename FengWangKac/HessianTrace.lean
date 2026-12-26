import FengWangKac.Initial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Continuity of the logarithmic gradient up to the initial time

On every bounded ball, the weighted Hessian estimate gives a uniform
quadratic remainder for spatial increments of the logarithm. Its finite
differences therefore approximate each gradient coordinate uniformly
near every point, including those at time zero.
-/

noncomputable section

open Real Set Filter Metric InnerProductSpace
open scoped Topology InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {H : ℝ}

/-- Taylor bound without a continuity assumption on the Hessian. -/
theorem logDensity_taylor (hH : 0 ≤ H) (hd : Differentiable ℝ (logDensity f))
    (hg : Differentiable ℝ (logGradient f)) (hb : ∀ v, ‖logHessian f v‖ ≤ H * bracket v ^ 2)
    (v w : Velocity) :
    |logDensity f (v + w) - logDensity f v - ⟪logGradient f v,w⟫_ℝ| ≤
      H * (1 + (‖v‖ + ‖w‖) ^ 2) * ‖w‖ ^ 2 := by
  let g := fun r : ℝ => logDensity f (v + r • w)
  have hder (r : ℝ) : HasDerivAt g ⟪logGradient f (v + r • w),w⟫_ℝ r := by
    have hline : HasDerivAt (fun s : ℝ => v + s • w) w r := by
      simpa using ((hasDerivAt_id' r).smul_const w).const_add v
    simpa only [g,logGradient,gradient,toDual_symm_apply,Function.comp_def] using
      ((hd (v + r • w)).hasFDerivAt.comp_hasDerivAt r hline)
  have hdiff : Differentiable ℝ g := fun r => (hder r).differentiableAt
  obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope g zero_lt_one hdiff.continuous.continuousOn
    hdiff.differentiableOn
  rw [(hder r).deriv] at he
  simp only [g,one_smul,zero_smul,add_zero,sub_zero,div_one] at he
  have hw : ‖r • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le
  have hbound (u : Velocity) (hu : u ∈ closedBall 0 (‖v‖ + ‖w‖)) :
      ‖fderiv ℝ (logGradient f) u‖ ≤ H * (1 + (‖v‖ + ‖w‖) ^ 2) := by
    rw [mem_closedBall,dist_zero_right] at hu
    refine (hb u).trans (mul_le_mul_of_nonneg_left ?_ hH)
    rw [bracket_sq]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg u) hu 2)
  have hmean := (convex_closedBall (0 : Velocity) (‖v‖ + ‖w‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hg x) hbound (x := v) (y := v + r • w)
    (by rw [mem_closedBall,dist_zero_right]; exact le_add_of_nonneg_right (norm_nonneg _))
    (by rw [mem_closedBall,dist_zero_right]
        exact (norm_add_le _ _).trans (add_le_add le_rfl hw))
  rw [add_sub_cancel_left] at hmean
  rw [← he,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [sq ‖w‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hmean.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
    (norm_nonneg _)

private theorem finite_difference_error (hH : 0 ≤ H)
    (hd : Differentiable ℝ (logDensity f)) (hg : Differentiable ℝ (logGradient f))
    (hb : ∀ v, ‖logHessian f v‖ ≤ H * bracket v ^ 2)
    (v w : Velocity) (hw : ‖w‖ = 1) {R h : ℝ} (hv : ‖v‖ ≤ R) (hh : h ∈ Ioc 0 1) :
    dist ((logDensity f (v + h • w) - logDensity f v) / h) ⟪logGradient f v,w⟫_ℝ ≤
      H * (1 + (R + 1) ^ 2) * h := by
  have he := logDensity_taylor hH hd hg hb v (h • w)
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg hh.1.le,hw,mul_one] at he
  rw [Real.dist_eq,div_sub' hh.1.ne',abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1,mul_assoc,← sq]
  refine he.trans ?_
  have h₀ := hh.1
  have h₁ := hh.2
  gcongr

private theorem small_step {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ h ∈ Ioc (0 : ℝ) 1, C * h < ε := by
  let h := min 1 (ε / (C + 1))
  have hh : 0 < h := by unfold h; positivity
  have hle : (C + 1) * h ≤ ε := (le_div_iff₀' (by positivity : 0 < C + 1)).mp (min_le_right _ _)
  exact ⟨h,⟨hh,min_le_left _ _⟩,by linarith⟩

variable {u : ℝ → Velocity → ℝ}

private theorem continuousOn_logGradient_direction
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hd : ∀ t, 0 ≤ t → Differentiable ℝ (logDensity (u t)))
    (hg : ∀ t, 0 ≤ t → Differentiable ℝ (logGradient (u t)))
    (hb : ∀ t, 0 ≤ t → ∀ v, ‖logHessian (u t) v‖ ≤ H * bracket v ^ 2)
    (w : Velocity) (hw : ‖w‖ = 1) :
    ContinuousOn (fun z : ℝ × Velocity => ⟪logGradient (u z.1) z.2,w⟫_ℝ)
      (Ici 0 ×ˢ univ) := by
  have hH : 0 ≤ H := by
    simpa only [bracket_sq,norm_zero,zero_pow (by decide : 2 ≠ (0 : ℕ)),add_zero,mul_one] using
      (norm_nonneg _).trans (hb 0 le_rfl 0)
  let S := Ici (0 : ℝ) ×ˢ (univ : Set Velocity)
  let g := fun z : ℝ × Velocity => ⟪logGradient (u z.1) z.2,w⟫_ℝ
  let l := fun z : ℝ × Velocity => logDensity (u z.1) z.2
  have hl : ContinuousOn l S := hc.log fun z hz => (hp _ hz.1 _).ne'
  intro z hz
  change Tendsto g (𝓝[S] z) (𝓝 (g z))
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let R := ‖z.2‖ + 1
  have he : 0 < ε / 3 := by positivity
  obtain ⟨h,hh,hsmall⟩ := small_step (by positivity : 0 ≤ H * (1 + (R + 1) ^ 2)) he
  let T := fun y : ℝ × Velocity => (y.1,y.2 + h • w)
  let A := fun y : ℝ × Velocity => (l (T y) - l y) / h
  have hT : Continuous T := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hA : ContinuousOn A S :=
    ((hl.comp hT.continuousOn (fun _ hy => ⟨hy.1,mem_univ _⟩)).sub hl).div_const _
  have herr (y : ℝ × Velocity) (hy : y ∈ S) (hR : ‖y.2‖ ≤ R) : dist (A y) (g y) < ε / 3 :=
    (finite_difference_error hH (hd _ hy.1) (hg _ hy.1) (hb _ hy.1) y.2 w hw hR hh).trans_lt hsmall
  have hr : ‖z.2‖ < R := lt_add_one _
  have hnear : ∀ᶠ y in 𝓝[S] z, ‖y.2‖ < R :=
    (continuous_snd.norm.continuousWithinAt : ContinuousWithinAt
      (fun y : ℝ × Velocity => ‖y.2‖) S z).tendsto.eventually (gt_mem_nhds hr)
  filter_upwards [hnear,self_mem_nhdsWithin,Metric.tendsto_nhds.mp (hA z hz).tendsto _ he]
    with y hy hy' hclose
  have hyerr := herr y hy' hy.le
  rw [dist_comm] at hyerr
  linarith only [hyerr,herr z hz hr.le,hclose,dist_triangle (g y) (A y) (g z),
    dist_triangle (A y) (A z) (g z)]

/-- The velocity score is jointly continuous through time zero. The only
time regularity required here is joint continuity of the density. -/
theorem continuousOn_logGradient_of_hessian {f : ℝ → Velocity → ℝ}
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v)
    (hc : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hd : ∀ t, 0 ≤ t → Differentiable ℝ (logDensity (f t)))
    (hg : ∀ t, 0 ≤ t → Differentiable ℝ (logGradient (f t)))
    (hb : ∀ t, 0 ≤ t → ∀ v, ‖logHessian (f t) v‖ ≤ H * bracket v ^ 2) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hcoord : ContinuousOn (fun z : ℝ × Velocity => fun i : Fin 3 =>
      logGradient (f z.1) z.2 i) (Ici 0 ×ˢ univ) := by
    apply continuousOn_pi.mpr
    intro i
    simpa only [EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] using
      continuousOn_logGradient_direction hp hc hd hg hb (EuclideanSpace.single i 1)
        (by rw [EuclideanSpace.norm_single,norm_one])
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn hcoord

end FengWangKac
