import FengWangKac.HessianTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recovering continuity of the score from the logarithmic Hessian

A single finite increment of the logarithm determines each component
of its gradient once the second derivative is known along the segment.
Integrating the second derivative with its linear weight therefore
recovers continuity at time zero without a uniform growth bound.
-/

noncomputable section
open Real MeasureTheory Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

/-- Integral remainder formula along an arbitrary velocity direction. -/
theorem logGradient_integral_formula {f : Velocity → ℝ}
    (hd : Differentiable ℝ (logDensity f)) (hg : Differentiable ℝ (logGradient f))
    (hh : Continuous (logHessian f)) (v w : Velocity) :
    ⟪logGradient f v,w⟫_ℝ = logDensity f (v + w) - logDensity f v -
      ∫ r in (0 : ℝ)..1, (1 - r) * ⟪logHessian f (v + r • w) w,w⟫_ℝ := by
  let x := fun r : ℝ => v + r • w
  let g := fun r : ℝ => logDensity f (x r) + (1 - r) * ⟪logGradient f (x r),w⟫_ℝ
  let k := fun r : ℝ => (1 - r) * ⟪logHessian f (x r) w,w⟫_ℝ
  have hx (r : ℝ) : HasDerivAt x w r := by
    simpa [x] using ((hasDerivAt_id' r).smul_const w).const_add v
  have hk : Continuous k :=
    (continuous_const.sub continuous_id).mul
      (((hh.comp (continuous_iff_continuousAt.mpr fun r => (hx r).continuousAt)).clm_apply
        continuous_const).inner (𝕜 := ℝ) continuous_const)
  have he (r : ℝ) : HasDerivAt g (k r) r := by
    have h₁ : HasDerivAt (fun s => logDensity f (x s)) ⟪logGradient f (x r),w⟫_ℝ r := by
      simpa only [logGradient,gradient,toDual_symm_apply,Function.comp_def] using
        (hd (x r)).hasFDerivAt.comp_hasDerivAt r (hx r)
    have h₂ : HasDerivAt (fun s => ⟪logGradient f (x s),w⟫_ℝ)
        ⟪logHessian f (x r) w,w⟫_ℝ r := by
      simpa only [logHessian,Function.comp_def,inner_zero_right,zero_add] using
        ((hg (x r)).hasFDerivAt.comp_hasDerivAt r (hx r)).inner ℝ (hasDerivAt_const r w)
    convert h₁.add (((hasDerivAt_id' r).const_sub 1).fun_mul h₂) using 1
    unfold k
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => he r) (hk.intervalIntegrable 0 1)
  simp only [g,x,one_smul,zero_smul,add_zero,sub_self,zero_mul,sub_zero,one_mul] at hi
  change _ = _ - ∫ r in (0 : ℝ)..1, k r
  rw [hi]
  ring

private theorem continuousOn_direction_of_continuous_hessian {f : ℝ → Velocity → ℝ}
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v)
    (hc : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hd : ∀ t, 0 ≤ t → Differentiable ℝ (logDensity (f t)))
    (hg : ∀ t, 0 ≤ t → Differentiable ℝ (logGradient (f t)))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (w : Velocity) :
    ContinuousOn (fun z : ℝ × Velocity => ⟪logGradient (f z.1) z.2,w⟫_ℝ) (Ici 0 ×ˢ univ) := by
  let S := Ici (0 : ℝ) ×ˢ (univ : Set Velocity)
  let l := fun z : ℝ × Velocity => logDensity (f z.1) z.2
  have hl : ContinuousOn l S := hc.log fun z hz => (hp _ hz.1 _).ne'
  let k := fun (z : S) (r : ℝ) =>
    (1 - r) * ⟪logHessian (f z.1.1) (z.1.2 + r • w) w,w⟫_ℝ
  have hk : Continuous (Function.uncurry k) := by
    let φ := fun y : S × ℝ => (y.1.1.1, y.1.1.2 + y.2 • w)
    have hφ : Continuous φ := by unfold φ; fun_prop
    have hH := hh.comp_continuous hφ (fun y => ⟨y.1.2.1,mem_univ _⟩)
    exact (continuous_const.sub continuous_snd).mul
      ((hH.clm_apply continuous_const).inner (𝕜 := ℝ) continuous_const)
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := k) hk 0 1
  let T := fun z : S => (z.1.1,z.1.2 + w)
  have hT : Continuous T := by unfold T; fun_prop
  have h₁ := hl.comp_continuous hT (fun z => ⟨z.2.1,mem_univ _⟩)
  have h₀ : Continuous (fun z : S => l z.1) := continuousOn_iff_continuous_restrict.mp hl
  rw [continuousOn_iff_continuous_restrict]
  convert (h₁.sub h₀).sub hint using 1
  funext z
  have hs : Continuous (logHessian (f z.1.1)) :=
    hh.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨z.2.1,mem_univ _⟩)
  exact logGradient_integral_formula (hd _ z.2.1) (hg _ z.2.1) hs z.1.2 w

/-- Joint continuity of the density and the logarithmic Hessian implies
joint continuity of the logarithmic gradient, including at time zero. -/
theorem continuousOn_logGradient_of_continuous_hessian {f : ℝ → Velocity → ℝ}
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v)
    (hc : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hd : ∀ t, 0 ≤ t → Differentiable ℝ (logDensity (f t)))
    (hg : ∀ t, 0 ≤ t → Differentiable ℝ (logGradient (f t)))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ) := by
  have hcoord : ContinuousOn (fun z : ℝ × Velocity => fun i : Fin 3 =>
      logGradient (f z.1) z.2 i) (Ici 0 ×ˢ univ) := by
    apply continuousOn_pi.mpr
    intro i
    simpa only [EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul] using
      continuousOn_direction_of_continuous_hessian hp hc hd hg hh (EuclideanSpace.single i 1)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn hcoord

end FengWangKac
