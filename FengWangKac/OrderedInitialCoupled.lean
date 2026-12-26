import FengWangKac.OrderedInitialDissipation
import FengWangKac.OrderedInitialLocal

/-!
# The coupled equation for the vector of centered differences

At each endpoint the perturbed frame gives a quadratic approximation
to the diffusion. The upper derivative estimate controls the resulting
error. The first-order coupling costs one square of the dissipation.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein
open InitialDifference (diff coupled)

variable {k : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {K c M t R B D : ℝ} {b : DiffusionFrame} {x h : Velocity}

theorem DifferenceData.hessian {f : Velocity → ℝ} {S : Velocity → DiffusionFrame}
    (d : DifferenceData k M R f S) (I : Index k) (v : Velocity) (hv : ‖v‖ ≤ R+1) :
    ‖fderiv ℝ (gradient (orderedD I f)) v‖ ≤ 9*M :=
  hessian_bound ((smooth_gradient (orderedD_smooth d.smooth I)).differentiable (by simp)) v
    (fun i j => d.derivative (i::j::List.ofFn I) (by simp) v hv)

def coupledCost (k : ℕ) (M c D : ℝ) :=
  2*(D*(9*M)) + changeCost k M (dissCost M c D)

theorem coupledCost_pos (k : ℕ) (hM : 0 < M) (hc : 0 < c) (hD : 0 < D) :
    0 < coupledCost k M c D := by
  have hh : 0 < dissCost M c D := by unfold dissCost; positivity
  exact add_pos (by positivity) (changeCost_pos k hM hh)

namespace Data

variable (d : Data k u σ K c)
include d

theorem residual (ht : 0 < t) (x h : Velocity) (I : Index k) (b : DiffusionFrame) :
    let g := component u I
    deriv (fun s => diff (g s) x h) t - coupled (g t) (σ t x) b x h =
      (frameLaplacian (σ t (x+h)) (g t) (x+h) -
        frameLaplacian (fun i => σ t x i + b i) (g t) (x+h)) +
      (frameLaplacian (σ t (x-h)) (g t) (x-h) -
        frameLaplacian (fun i => σ t x i - b i) (g t) (x-h)) +
      diff (force (u t) (σ t) I) x h := by
  intro g
  have ht' (v) := (d.component_time I ht v).hasDerivAt
  have he := ((ht' (x+h)).add (ht' (x-h))).sub ((ht' x).const_mul 2)
  simp only [Pi.add_def,Pi.sub_def] at he
  have hh (v) := d.equation (Nat.le_succ k) I ht v
  simp only [scoreOperator,frameBilinear,inner_zero_left,zero_mul,Finset.sum_const_zero,
    mul_zero,sub_zero] at hh
  unfold g diff coupled
  rw [he.deriv,← hh,← hh,← hh]
  ring

theorem residual_bound (ht : 0 < t) (hR : 0 < R) (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ 1)
    (dm : DifferenceData k M R (u t) (σ t)) (hD : 0 < D)
    (hb : frameTrace b ≤ D*‖h‖^2)
    (he : ∀ e : ℝ, |e| = 1 → ∀ H : Velocity →L[ℝ] Velocity,
      |frameHessian (σ t (x + e • h)) H - frameHessian (fun i => σ t x i + e • b i) H| ≤
        D * ‖H‖ * ‖h‖ ^ 2) (I : Index k) :
    |deriv (fun s => diff (component u I s) x h) t -
      coupled (component u I t) (σ t x) b x h| ≤
      coupledCost k M (rate c R) D * (‖h‖^2 + √(diss k (u t) (σ t x) b x h)) := by
  have hM := dm.pos
  have hs := orderedD_smooth dm.smooth I
  have ht' := InitialCoupling.endpoint (u := component u I) (σ := σ) (t := t)
    hs hD (dm.hessian I) hx hh he
  have h₁ := ht' 1 abs_one
  have h₂ := ht' (-1) (by norm_num)
  simp only [one_smul] at h₁
  simp only [neg_smul,one_smul,← sub_eq_add_neg] at h₂
  have hc := rate_pos d.cpos hR
  have h₃ := dm.force_difference hx hh
    (show 9*M ≤ dissCost M (rate c R) D from le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (sqrt_nonneg _))
    (dm.high_difference hx hh hc (d.frame_lower ht hx) hD hb) I
  rw [d.residual ht]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans ?_)
  unfold coupledCost
  rw [add_mul]
  exact add_le_add (by linarith only [show 0 ≤ D*M*√(diss k (u t) (σ t x) b x h) by positivity]) le_rfl

end Data
end FengWangKac.OrderedInitial
