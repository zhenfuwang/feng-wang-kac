import FengWangKac.HigherContraction

/-!
# Second-order Leibniz rule for the diffusion term

The directions p and q are ordered and can coincide. In this case the two
first-order commutators are identical and both are retained. No change of
order of the second derivatives of the diffusion coefficient is needed.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Higher
open Bernstein

variable {σ : Velocity → DiffusionFrame} {f : Velocity → ℝ} {A : Entries}

theorem entries_regular (hd : ∀ r, Differentiable ℝ (fun x => frameQuadratic (σ x) r)) :
    regular (entries σ) := fun i j => frame_fixed_diff hd (basis i) (basis j)

/-- Freeze the second derivatives of f at v while varying the coefficient at x. -/
def frozen (A : Entries) (f : Velocity → ℝ) (v x : Velocity) :=
  ∑ i, ∑ j, A i j x * D (basis i) (D (basis j) f) v

theorem frozen_diff (ha : regular A) (f : Velocity → ℝ) (v q : Velocity) :
    D q (frozen A f v) = frozen (partialEntries q A) f v := by
  funext x
  let X := fun i j y => A i j y * D (basis i) (D (basis j) f) v
  have hx (i j : Fin 3) : Differentiable ℝ (X i j) := (ha i j).mul_const _
  refine (D_matrix X hx q x).trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [D, X, partialEntries, fderiv_mul_const (ha i j x),
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem frozen_entries (hf : ContDiff ℝ ∞ f) (σ : Velocity → DiffusionFrame) (v : Velocity) :
    frozen (entries σ) f v = fun x => frameHessian (σ x) (fderiv ℝ (gradient f) v) :=
  funext fun x => (frozen_expansion hf σ v x).symm

theorem contract_leibniz (q p : Velocity) (ha : regular A) (ha' : regular (partialEntries q A))
    (hf : ContDiff ℝ ∞ f) (v : Velocity) :
    D p (D q (contract A f)) v =
      contract A (D p (D q f)) v +
      D p (frozen A (D q f) v) v + D q (frozen A (D p f) v) v +
      D p (D q (frozen A f v)) v := by
  have he : D q (contract A f) = fun x =>
      contract (partialEntries q A) f x + contract A (D q f) x :=
    funext fun x => contract_derivative ha hf q x
  rw [he, D_add (contract_diff ha' hf) (contract_diff ha (smooth_D hf q)),
    contract_derivative ha' hf, contract_derivative ha (smooth_D hf q),
    frozen_diff ha, frozen_diff ha, frozen_diff ha, frozen_diff ha']
  change _ = contract A (D p (D q f)) v + contract (partialEntries p A) (D q f) v +
    contract (partialEntries q A) (D p f) v + contract (partialEntries p (partialEntries q A)) f v
  ring

theorem laplacian_leibniz (ha : regular (entries σ))
    (ha' : ∀ q, regular (partialEntries q (entries σ)))
    (hf : ContDiff ℝ ∞ f) (p q v : Velocity) :
    D p (D q (fun x => frameLaplacian (σ x) f x)) v =
      frameLaplacian (σ v) (D p (D q f)) v +
      D p (fun x => frameHessian (σ x) (fderiv ℝ (gradient (D q f)) v)) v +
      D q (fun x => frameHessian (σ x) (fderiv ℝ (gradient (D p f)) v)) v +
      D p (D q (fun x => frameHessian (σ x) (fderiv ℝ (gradient f) v))) v := by
  have h := contract_leibniz q p ha (ha' q) hf v
  rw [contract_entries hf, contract_entries (smooth_D (smooth_D hf q) p),
    frozen_entries (smooth_D hf q), frozen_entries (smooth_D hf p), frozen_entries hf] at h
  exact h

end FengWangKac.Higher
