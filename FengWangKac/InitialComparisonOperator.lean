import FengWangKac.LocalLandauFiniteBarrier
import FengWangKac.BernsteinQuotient
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Strict parabolic comparison starting at positive time

The initial slice for comparison can be chosen strictly after time
zero. This allows the weighted derivative term to be estimated without
assuming that its initial trace exists.
-/

noncomputable section
open Set
open scoped ContDiff

namespace FengWangKac.InitialComparison

variable {u f : ℝ → Velocity → ℝ} {s t T : ℝ} {x : Velocity}

/-- Comparison of two functions with no drift. It suffices to know
the strict inequality at points where the claimed ordering fails. -/
theorem compare_from_positive (σ : ℝ → Velocity → DiffusionFrame)
    (hs : 0 < s) (hst : s ≤ T)
    (hc : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hc' : ContinuousOn (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hu : ∀ t, 0 < t → ContDiff ℝ (1+1) (u t))
    (hf : ∀ t, 0 < t → ContDiff ℝ (1+1) (f t))
    (du : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun r => u r v) t)
    (df : ∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun r => f r v) t)
    (hinit : ∀ v, u s v ≤ f s v)
    (htail : ∃ R : ℝ, ∀ t ∈ Icc s T, ∀ v, R < ‖v‖ → u t v ≤ f t v)
    (hpde : ∀ t ∈ Ioc s T, ∀ v, f t v < u t v →
      scoreOperator (σ t v) 0 u t v < scoreOperator (σ t v) 0 f t v)
    (v : Velocity) : u T v ≤ f T v := by
  have hpos (t : ℝ) (ht : 0 ≤ t) := add_pos_of_pos_of_nonneg hs ht
  have hm : MapsTo (fun z : ℝ × Velocity => (s+z.1,z.2)) (Ici 0 ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun z hz => ⟨hpos _ hz.1,mem_univ _⟩
  have hcont : Continuous (fun z : ℝ × Velocity => (s+z.1,z.2)) := by fun_prop
  have hd (t : ℝ) : DifferentiableAt ℝ (fun r => s+r) t := by fun_prop
  suffices u (s+(T-s)) v ≤ f (s+(T-s)) v by
    simpa only [show s+(T-s) = T by ring] using this
  refine parabolic_comparison_until (u := fun r => u (s+r)) (f := fun r => f (s+r))
    (fun r => σ (s+r)) ((hc.comp hcont.continuousOn hm).sub (hc'.comp hcont.continuousOn hm))
    (fun t ht => hu _ (hpos t ht.le)) (fun t ht => hf _ (hpos t ht.le))
    (fun t ht x => (du _ (hpos t ht.le) x).comp t (hd t))
    (fun t ht x => (df _ (hpos t ht.le) x).comp t (hd t))
    (by simpa only [add_zero] using hinit) ?_ ?_ (T-s) (sub_nonneg.mpr hst) le_rfl v
  · intro b _ hb ε hε
    obtain ⟨R,hR⟩ := htail
    refine ⟨R+1,fun t ht x hx => ?_⟩
    exact (sub_nonpos.mpr (hR _ ⟨le_add_of_nonneg_right ht.1,
      by linarith only [ht.2,hb]⟩ x ((lt_add_one R).trans_le hx))).trans hε.le
  · intro t ht ht' x hx
    have h := hpde (s+t) ⟨lt_add_of_pos_right _ ht,by linarith only [ht']⟩ x hx
    rw [deriv_comp_const_add (fun r => u r x) s t, deriv_comp_const_add (fun r => f r x) s t]
    simpa only [scoreOperator,frameBilinear,inner_zero_left,zero_mul,Finset.sum_const_zero,
      mul_zero,sub_zero] using h

private theorem laplacian_add (hu : ContDiff ℝ (1+1) (u t))
    (hf : ContDiff ℝ (1+1) (f t)) (S : DiffusionFrame) (x : Velocity) :
    frameLaplacian S (fun v => u t v + f t v) x =
      frameLaplacian S (u t) x + frameLaplacian S (f t) x := by
  unfold frameLaplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let γ := fun r : ℝ => x + r • S i
  have hg : ContDiff ℝ (1+1) γ := by unfold γ; fun_prop
  have h₁ := hu.comp hg
  have h₂ := hf.comp hg
  have he : deriv (fun r => (u t ∘ γ) r + (f t ∘ γ) r) =
      deriv (u t ∘ γ) + deriv (f t ∘ γ) :=
    funext fun r => deriv_fun_add (h₁.differentiable (by simp) r) (h₂.differentiable (by simp) r)
  change deriv (deriv (fun r => (u t ∘ γ) r + (f t ∘ γ) r)) 0 = _
  rw [he]
  exact deriv_add (h₁.deriv'.differentiable le_rfl 0) (h₂.deriv'.differentiable le_rfl 0)

private theorem operator_add (hu : ContDiff ℝ (1+1) (u t)) (hf : ContDiff ℝ (1+1) (f t))
    (du : DifferentiableAt ℝ (fun r => u r x) t) (df : DifferentiableAt ℝ (fun r => f r x) t)
    (S : DiffusionFrame) :
    scoreOperator S 0 (fun r v => u r v + f r v) t x =
      scoreOperator S 0 u t x + scoreOperator S 0 f t x := by
  simp only [scoreOperator,frameBilinear,inner_zero_left,zero_mul,Finset.sum_const_zero,
    mul_zero,sub_zero,laplacian_add hu hf,deriv_fun_add du df]
  ring

theorem operator_scale (K : ℝ) (hu : ContDiff ℝ (1+1) (u t))
    (du : DifferentiableAt ℝ (fun r => u r x) t) (S : DiffusionFrame) :
    scoreOperator S 0 (fun r v => K * u r v) t x = K * scoreOperator S 0 u t x := by
  rw [scoreOperator_mul (f := fun _ _ => K) (g := u) contDiff_const hu
    (differentiableAt_const _) du]
  simp [scoreOperator,frameLaplacian,directionalSecond,frameBilinear,gradient]

/-- Product rule for the time-weighted sum. The unweighted term
in the result is absorbed by dissipation in the lower estimate. -/
theorem operator_sum (s B : ℝ) (hu : ContDiff ℝ (1+1) (u t))
    (hf : ContDiff ℝ (1+1) (f t)) (du : DifferentiableAt ℝ (fun r => u r x) t)
    (df : DifferentiableAt ℝ (fun r => f r x) t) (S : DiffusionFrame) :
    scoreOperator S 0 (fun r v => (r-s) * u r v + B * f r v) t x =
      u t x + (t-s) * scoreOperator S 0 u t x + B * scoreOperator S 0 f t x := by
  have hd : HasDerivAt (fun r : ℝ => r-s) 1 t := (hasDerivAt_id' t).sub_const _
  rw [operator_add (u := fun r v => (r-s) * u r v) (f := fun r v => B * f r v)
    (contDiff_const.mul hu) (contDiff_const.mul hf)
    (hd.differentiableAt.mul du) (df.const_mul B),
    operator_scale B hf df, scoreOperator_mul (f := fun r _ => r-s) (g := u)
      contDiff_const hu hd.differentiableAt du]
  have he : scoreOperator S 0 (fun r _ => r-s) t x = 1 := by
    simp [scoreOperator,hd.deriv,frameLaplacian,directionalSecond,frameBilinear]
  rw [he]
  simp [gradient,frameBilinear,add_comm (u t x)]

end FengWangKac.InitialComparison
