import FengWangKac.UpperBarrierComparison
import FengWangKac.MomentCoefficientUpper

/-!
# A widening Gaussian barrier

An upper bound on the diffusion matrix follows from unit mass and a
supremum bound alone. With such a bound C the Gaussian inverse width
can decrease as 1/(L+4Ct). This gives an integrable envelope on every
finite time interval before any positive-time moment estimate.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.MomentGrowth

variable {L C t ε : ℝ}

def beta (L C t : ℝ) := (L + 4*C*t)⁻¹

theorem beta_pos (hL : 0 < L) (hC : 0 < C) (ht : 0 ≤ t) : 0 < beta L C t := by
  unfold beta
  positivity

def widening (L C t : ℝ) := gaussianBarrier L (beta L C t) 0 t

theorem widening_eq (L C t : ℝ) (v : Velocity) :
    widening L C t v = L * exp (-beta L C t * ‖v‖ ^ 2) := by
  simp [widening,gaussianBarrier]

theorem widening_smooth (L C t : ℝ) : ContDiff ℝ (1+1) (widening L C t) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).exp

theorem widening_time (hL : 0 < L) (hC : 0 < C) (ht : 0 < t) (v : Velocity) :
    HasDerivAt (fun s => widening L C s v)
      (widening L C t v * (4 * beta L C t ^ 2 * (C * ‖v‖ ^ 2))) t := by
  have hβ : HasDerivAt (beta L C) (-(4*C) / (L+4*C*t)^2) t := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' t).const_mul (4*C)).const_add L).inv (by positivity))
  simp_rw [widening_eq]
  convert ((hβ.neg.mul_const (‖v‖ ^ 2)).exp.const_mul L) using 1
  simp only [Pi.neg_apply,beta,inv_pow]
  ring

def perturbed (L C ε t : ℝ) (v : Velocity) := widening L C t v + ε * (1 + ‖v‖ ^ 2)

theorem perturbed_smooth (L C ε t : ℝ) : ContDiff ℝ (1+1) (perturbed L C ε t) :=
  (widening_smooth L C t).add (contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ)))

theorem perturbed_continuous (hL : 0 < L) (hC : 0 < C) (ε : ℝ) :
    ContinuousOn (Function.uncurry (perturbed L C ε)) (Ici 0 ×ˢ univ) := by
  have hβ : ContinuousOn (fun z : ℝ × Velocity => beta L C z.1) (Ici 0 ×ˢ univ) := by
    refine (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn.inv₀ ?_
    intro z hz
    have ht : 0 ≤ z.1 := hz.1
    positivity
  unfold Function.uncurry perturbed
  simp only [widening_eq]
  fun_prop

private theorem second_perturbed (L C ε t : ℝ) (v w : Velocity) :
    directionalSecond (perturbed L C ε t) v w =
      directionalSecond (widening L C t) v w + 2 * ε * ‖w‖ ^ 2 := by
  let γ (s : ℝ) := v + s • w
  let G := widening L C t ∘ γ
  have hc : ContDiff ℝ (1+1) γ := by unfold γ; fun_prop
  have hg : ContDiff ℝ (1+1) G := (widening_smooth L C t).comp hc
  have he : deriv (fun s => perturbed L C ε t (γ s)) =
      fun s => deriv G s + ε * (2 * (⟪v,w⟫_ℝ + s * ‖w‖ ^ 2)) := by
    funext s
    have hd : HasDerivAt γ w s := by
      simpa [γ] using ((hasDerivAt_id' s).smul_const w).const_add v
    have hh := ((hg.differentiable (by simp) s).hasDerivAt.add
      ((hd.norm_sq.const_add 1).const_mul ε)).deriv
    simpa only [perturbed,G,γ,Function.comp_def,inner_add_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq] using hh
  change deriv (deriv (fun s => perturbed L C ε t (γ s))) 0 =
    deriv (deriv G) 0 + 2 * ε * ‖w‖ ^ 2
  rw [he]
  have hd := (hg.deriv'.differentiable le_rfl 0).hasDerivAt
  have hx := (((((hasDerivAt_id' (0:ℝ)).mul_const (‖w‖^2)).const_add ⟪v,w⟫_ℝ).const_mul
    2).const_mul ε)
  exact (hd.add hx).deriv.trans (by ring)

theorem perturbed_residual (hL : 0 < L) (hC : 0 < C) (ht : 0 < t) (v : Velocity)
    (S : DiffusionFrame) (hb : frameQuadratic S v ≤ C * ‖v‖ ^ 2) (ε : ℝ) :
    -(2 * ε * frameTrace S) ≤ deriv (fun s => perturbed L C ε s v) t -
      frameLaplacian S (perturbed L C ε t) v := by
  have he : frameLaplacian S (perturbed L C ε t) v =
      frameLaplacian S (widening L C t) v + 2 * ε * frameTrace S := by
    simp only [frameLaplacian,second_perturbed,frameTrace,Finset.sum_add_distrib,Finset.mul_sum]
  have hd := ((widening_time hL hC ht v).add_const (ε * (1 + ‖v‖ ^ 2))).deriv
  rw [he,show deriv (fun s => perturbed L C ε s v) t = _ from hd,widening,
    frameLaplacian_gaussianBarrier]
  have ht' : 0 ≤ frameTrace S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hβ := beta_pos hL hC ht.le
  have h₀ := gaussianBarrier_pos hL (beta L C t) 0 t v
  linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg h₀.le
    (by positivity : 0 ≤ 4 * beta L C t ^ 2)),
    mul_nonneg h₀.le (mul_nonneg (mul_pos zero_lt_two hβ).le ht')]

end FengWangKac.MomentGrowth
