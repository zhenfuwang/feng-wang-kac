import FengWangKac.OrderedInitialSource

/-!
# Energy of the ordered Taylor remainders

The next tensor consists of the three coordinate derivatives of each
component of the current tensor. The same identity holds for the first
derivatives of the residual after subtracting the initial affine map.
-/

noncomputable section
open Set Real
open Finset (sum_nonneg sum_le_sum mul_sum sum_sub_distrib sum_comm sum_congr)
open scoped ContDiff InnerProductSpace

namespace FengWangKac.OrderedInitial
open Higher Bernstein HigherBernstein InitialBernstein

variable {k j : ℕ} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
    {K c t : ℝ} {v : Velocity}

def offset (u : ℝ → Velocity → ℝ) (y : Velocity) (I : Index k) (t : ℝ) (v : Velocity) :=
  component u I t v - component u I 0 y

def square {ι : Type} [Fintype ι] (g : ι → ℝ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  ∑ i, (g i t v)^2

def low (k : ℕ) (u : ℝ → Velocity → ℝ) (y : Velocity) :=
  square (fun I : Index k => residual (component u I) y)

def mid (k : ℕ) (u : ℝ → Velocity → ℝ) (y : Velocity) :=
  square (fun I : Index (k+1) => offset u y I)

theorem mid_nonneg (k) (u : ℝ → Velocity → ℝ) (y : Velocity) (t : ℝ) (v : Velocity) :
    0 ≤ mid k u y t v := sum_nonneg fun _ _ => sq_nonneg _

theorem square_smooth {ι : Type} [Fintype ι] {g : ι → ℝ → Velocity → ℝ}
    (hg : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (g i)) (Ioi 0 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (square g)) (Ioi 0 ×ˢ univ) :=
  ContDiffOn.sum fun i _ => (hg i).pow 2

theorem regular {f : ℝ → Velocity → ℝ}
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ)) (ht : 0 < t) :
    ContDiff ℝ (1+1) (f t) ∧ ∀ v, DifferentiableAt ℝ (fun s => f s v) t :=
  ⟨(smooth_space hs ht).of_le
    (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)),
    fun v => ordered_time_diff hs ht [] v⟩

theorem evolution {ι : Type} [Fintype ι] {g : ι → ℝ → Velocity → ℝ}
    (hg : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (g i)) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (S : DiffusionFrame) (v : Velocity)
    (he : ∀ p, c * ‖p‖^2 ≤ frameQuadratic S p) :
    scoreOperator S 0 (square g) t v ≤
      (∑ i, 2*g i t v * scoreOperator S 0 (g i) t v) -
      2*c * (∑ i, ‖gradient (g i t) v‖^2) := by
  have h0 (f) : scoreOperator S 0 f t v = higherOperator S 0 f t v := by
    simp [scoreOperator,higherOperator,frameBilinear]
  have hp (i) := regular (hg i) ht
  have hh : scoreOperator S 0 (square g) t v =
      ∑ i, scoreOperator S 0 (fun s x => g i s x * g i s x) t v := by
    unfold square
    simp only [h0,sq]
    exact operator_sum (g := fun i s x => g i s x * g i s x)
      (fun i => (smooth_space (hg i) ht).mul (smooth_space (hg i) ht))
      (fun i => ((hp i).2 v).mul ((hp i).2 v)) _ _
  rw [hh,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [scoreOperator_mul (f := g i) (g := g i) (hp i).1 (hp i).1
    ((hp i).2 v) ((hp i).2 v),frameBilinear_self]
  linarith only [he (gradient (g i t) v)]

theorem ordered_sum {f : Index k → Velocity → ℝ} {r : Index (k+1) → ℝ}
    (h : ∀ i I, D (basis i) (f I) v = r (Fin.cons i I)) :
    (∑ I, ‖gradient (f I) v‖^2) = ∑ I, (r I)^2 := by
  let e : Fin 3 × Index k ≃ Index (k+1) := Fin.consEquiv (fun _ => Fin 3)
  rw [← Equiv.sum_comp e (fun I => (r I)^2),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← basis_squares]
  exact sum_congr rfl fun i _ => by rw [gradient_inner,h]; rfl

namespace Data

variable (d : Data k u σ K c)
include d

theorem offset_smooth (y : Velocity) (I : Index j) :
    ContDiffOn ℝ ∞ (Function.uncurry (offset u y I)) (Ioi 0 ×ˢ univ) :=
  (d.component_smooth I).sub contDiffOn_const

theorem mid_smooth (y : Velocity) :
    ContDiffOn ℝ ∞ (Function.uncurry (mid k u y)) (Ioi 0 ×ˢ univ) :=
  square_smooth (fun _ => d.offset_smooth _ _)

theorem low_smooth (y : Velocity) :
    ContDiffOn ℝ ∞ (Function.uncurry (low k u y)) (Ioi 0 ×ˢ univ) :=
  square_smooth (fun I => residual_smooth (d.component_smooth I) y)

theorem offset_equation (I : Index (k+1)) (ht : 0 < t) (y v : Velocity) :
    scoreOperator (σ t v) 0 (offset u y I) t v = force (u t) (σ t) I v := by
  have hf : ContDiff ℝ ∞ (component u I t) := smooth_space (d.component_smooth I) ht
  have hg : ContDiff ℝ ∞ (offset u y I t) := smooth_space (d.offset_smooth y I) ht
  have hh : gradient (offset u y I t) = gradient (component u I t) := by
    funext v
    unfold offset
    simp only [gradient,fderiv_sub_const]
  have he : deriv (fun s => offset u y I s v) t = deriv (fun s => component u I s v) t :=
    deriv_sub_const _
  rw [← d.equation le_rfl I ht v,scoreOperator,scoreOperator,he,laplacian_hessian hf,
    laplacian_hessian hg,hh]

theorem residual_equation (I : Index k) (ht : 0 < t) (y v : Velocity) :
    scoreOperator (σ t v) 0 (residual (component u I) y) t v =
      force (u t) (σ t) I v := by
  have hf : ContDiff ℝ ∞ (component u I t) := smooth_space (d.component_smooth I) ht
  have hg : ContDiff ℝ ∞ (residual (component u I) y t) :=
    smooth_space (residual_smooth (d.component_smooth I) y) ht
  have he : deriv (fun s => residual (component u I) y s v) t =
      deriv (fun s => component u I s v) t := deriv_sub_const _
  rw [← d.equation (Nat.le_succ _) I ht v,scoreOperator,scoreOperator,he,
    laplacian_hessian hf,laplacian_hessian hg,residual_gradient (hf.differentiable (by simp)),
    fderiv_sub_const]
  simp [frameBilinear]

theorem low_gradient (y v : Velocity) (ht : 0 < t) :
    (∑ I : Index k, ‖gradient (residual (component u I) y t) v‖^2) = mid k u y t v := by
  refine ordered_sum (r := fun I => offset u y I t v) ?_
  intro i I
  have hd := (smooth_space (d.component_smooth I) ht).differentiable (by simp)
  rw [← gradient_inner,residual_gradient hd,inner_sub_left,gradient_inner,gradient_inner]
  simp only [offset,component,orderedD_cons]

omit d in
theorem mid_gradient (u : ℝ → Velocity → ℝ) (y v : Velocity) (t : ℝ) :
    (∑ I : Index (k+1), ‖gradient (offset u y I t) v‖^2) = orderedSquare (k+2) (u t) v := by
  refine ordered_sum (r := fun I => orderedD I (u t) v) ?_
  intro i I
  unfold offset component
  simp only [orderedD_cons,D,fderiv_sub_const]

end Data
end FengWangKac.OrderedInitial
