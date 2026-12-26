import FengWangKac.BernsteinMixed
import FengWangKac.BernsteinFrame

/-!
# Differentiating the nondivergence operator in coordinates

Fixed orthonormal coordinates turn the matrix contraction into a finite
sum of scalar products. Only the matrix entries are differentiated, so
there are no regularity conditions on a chosen diffusion square root.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Higher
open Bernstein

abbrev Entries := Fin 3 → Fin 3 → Velocity → ℝ

def basis (i : Fin 3) : Velocity := EuclideanSpace.single i 1

def entries (σ : Velocity → DiffusionFrame) : Entries :=
  fun i j v => frameBilinear (σ v) (basis i) (basis j)

def partialEntries (p : Velocity) (A : Entries) : Entries :=
  fun i j => D p (A i j)

def contract (A : Entries) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ i, ∑ j, A i j v * D (basis i) (D (basis j) f) v

def regular (A : Entries) : Prop := ∀ i j, Differentiable ℝ (A i j)

variable {A : Entries} {σ : Velocity → DiffusionFrame} {f : Velocity → ℝ}

theorem D_mul {g : Velocity → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p v : Velocity) :
    D p (fun x => f x * g x) v = D p f v * g v + f v * D p g v := by
  simp only [D, fderiv_fun_mul (hf v) (hg v), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem D_add {g : Velocity → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p v : Velocity) :
    D p (fun x => f x + g x) v = D p f v + D p g v := by
  simp only [D, fderiv_fun_add (hf v) (hg v), ContinuousLinearMap.add_apply]

theorem D_matrix (X : Fin 3 → Fin 3 → Velocity → ℝ)
    (hX : ∀ i j, Differentiable ℝ (X i j)) (p v : Velocity) :
    D p (fun x => ∑ i, ∑ j, X i j x) v = ∑ i, ∑ j, D p (X i j) v := by
  have hi (i : Fin 3) : Differentiable ℝ (fun x => ∑ j, X i j x) :=
    Differentiable.fun_sum fun j _ => hX i j
  rw [D_sum (fun i => hi i v)]
  exact sum_congr rfl fun i _ => D_sum (fun j => hX i j v) p

theorem contract_diff (hA : regular A) (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (contract A f) :=
  Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (hA i j).mul ((smooth_D (smooth_D hf _) _).differentiable (by simp))

private theorem commute_twice (hf : ContDiff ℝ ∞ f) (p d e x : Velocity) :
    D p (D d (D e f)) x = D d (D e (D p f)) x := by
  have he : D p (D e f) = D e (D p f) := funext fun _ => D_comm hf.contDiffAt p e
  rw [D_comm (smooth_D hf e).contDiffAt p d, he]

theorem contract_derivative (hA : regular A) (hf : ContDiff ℝ ∞ f) (p v : Velocity) :
    D p (contract A f) v =
      contract (partialEntries p A) f v + contract A (D p f) v := by
  let X := fun i j x => A i j x * D (basis i) (D (basis j) f) x
  have hh (i j : Fin 3) := (smooth_D (smooth_D hf (basis j)) (basis i)).differentiable (by simp)
  have hX (i j : Fin 3) : Differentiable ℝ (X i j) := (hA i j).mul (hh i j)
  refine (D_matrix X hX p v).trans ?_
  simp only [contract, partialEntries, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold X
  rw [D_mul (hA i j) (hh i j), commute_twice hf]

/-- The Hessian contraction at x with the function derivatives frozen at v. -/
theorem frozen_expansion (hf : ContDiff ℝ ∞ f) (σ : Velocity → DiffusionFrame)
    (v x : Velocity) :
    frameHessian (σ x) (fderiv ℝ (gradient f) v) =
      ∑ i, ∑ j, entries σ i j x * D (basis i) (D (basis j) f) v := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [frame_hessian_expand e]
  refine sum_congr rfl fun i _ => ?_
  rw [frame_expand e]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ⟪fderiv ℝ (gradient f) v (e i),e j⟫_ℝ = D (e i) (D (e j) f) v := by
    simpa only [gradient_inner] using
      (D_inner_const ((smooth_gradient hf).differentiable (by simp) v) (e i) (e j)).symm
  rw [h1, frameBilinear_comm, mul_comm]
  simp only [basis,entries,e,EuclideanSpace.basisFun_apply]

theorem contract_entries (hf : ContDiff ℝ ∞ f) (σ : Velocity → DiffusionFrame) :
    contract (entries σ) f = fun x => frameLaplacian (σ x) f x := by
  funext x
  rw [laplacian_hessian hf, frozen_expansion hf]
  rfl

end FengWangKac.Higher
