import FengWangKac.SharpSobolevTaylor

/-! # Classical gradients of continuous representatives -/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
variable {a : Velocity → Velocity} {b : Velocity → Velocity →L[ℝ] Velocity}

theorem WeakLog.pair (h : WeakLog J K u a b) (hu : Continuous u) (hJ : 0 ≤ J)
    (hK : 0 ≤ K) (x y : Velocity) :
    DifferentiableAt ℝ u x ∧ ‖gradient u x‖ ≤ 2*J*bracket x ∧
    ∃ ι : ℕ → ℕ, Tendsto ι atTop atTop ∧
      Tendsto (fun m => gradient (convolve (kernel (ι m)) u) x) atTop (𝓝 (gradient u x)) ∧
      Tendsto (fun m => gradient (convolve (kernel (ι m)) u) y) atTop (𝓝 (gradient u y)) := by
  let U := fun n => gradient (convolve (kernel n) u)
  let S := fun z => closedBall (0 : Velocity) (2*J*bracket z)
  have hs (n : ℕ) (z : Velocity) : U n z ∈ S z := by
    unfold S
    rw [mem_closedBall,dist_zero_right]
    exact h.gradient_bound hu hJ n z
  have ht : IsCompact (S x ×ˢ S y) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨p,hp,ι,hι,hi⟩ := ht.tendsto_subseq
    (x := fun n => (U n x,U n y)) (fun n => ⟨hs n x,hs n y⟩)
  have h₁ : Tendsto (fun m => U (ι m) x) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hi
  have h₂ : Tendsto (fun m => U (ι m) y) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hi
  obtain ⟨hx,he⟩ := h.limit_gradient hu hK hι.tendsto_atTop (p := p.1) (x := x) h₁
  have hf := (h.limit_gradient hu hK hι.tendsto_atTop (p := p.2) (x := y) h₂).2
  rw [he,hf]
  refine ⟨hx,?_,ι,hι.tendsto_atTop,h₁,h₂⟩
  simpa [S] using hp.1

theorem WeakLog.diff (h : WeakLog J K u a b) (hu : Continuous u) (hJ : 0 ≤ J)
    (hK : 0 ≤ K) : Differentiable ℝ u := fun x => (h.pair hu hJ hK x x).1

theorem WeakLog.grad_le (h : WeakLog J K u a b) (hu : Continuous u) (hJ : 0 ≤ J)
    (hK : 0 ≤ K) (x : Velocity) : ‖gradient u x‖ ≤ 2*J*bracket x :=
  (h.pair hu hJ hK x x).2.1

theorem WeakLog.lipschitz (h : WeakLog J K u a b) (hu : Continuous u) (hJ : 0 ≤ J)
    (hK : 0 ≤ K) (hb : ∀ w ∈ closedBall z R, 4*K*bracket w^2 ≤ B)
    (hx : x ∈ closedBall z R) (hy : y ∈ closedBall z R) :
    ‖gradient u x - gradient u y‖ ≤ B * ‖x-y‖ := by
  obtain ⟨_,_,ι,_,hi,hj⟩ := h.pair hu hJ hK x y
  refine le_of_tendsto (hi.sub hj).norm (Eventually.of_forall fun m => ?_)
  have hd := (smooth_gradient (convolve_smooth (regular (ι m)) (compact (ι m)) hu)).differentiable
    (by simp)
  exact (convex_closedBall z R).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hd w)
    (fun w hw => (h.hessian_bound hu hK (ι m) w).trans (hb w hw)) hy hx

end FengWangKac.Sharp.Sobolev
