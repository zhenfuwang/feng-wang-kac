import FengWangKac.HigherTime
import FengWangKac.HigherLeibniz

/-!
# The exact order-two commutator in Lemma 2.8

Differentiating each term of the nondivergence equation twice gives
two first derivatives of the coefficient contracted against third
derivatives of f, one second derivative against the Hessian, and the
differentiated reaction. The undifferentiated reaction coefficient is
included in the parabolic operator.
-/

noncomputable section
open Real Set
open scoped ContDiff

namespace FengWangKac
open Bernstein Higher

/-- The remainder S for an ordered pair of velocity directions. -/
def secondCommutator (σ : Velocity → DiffusionFrame) (f : Velocity → ℝ)
    (p q v : Velocity) :=
  D p (fun x => frameHessian (σ x) (fderiv ℝ (gradient (D q f)) v)) v +
  D q (fun x => frameHessian (σ x) (fderiv ℝ (gradient (D p f)) v)) v +
  D p (D q (fun x => frameHessian (σ x) (fderiv ℝ (gradient f) v))) v +
  8 * π * (f v * D p (D q f) v + 2 * D p f v * D q f v)

namespace Higher

variable {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame}

private theorem reaction_first (hf : ContDiff ℝ ∞ f) (q : Velocity) :
    D q (fun x => 8 * π * f x ^ 2) = fun x => 16 * π * (D q f x * f x) := by
  have h := hf.differentiable (by simp)
  funext v
  simp only [sq, D, fderiv_const_mul ((h v).fun_mul (h v)), fderiv_fun_mul (h v) (h v),
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  ring

private theorem reaction_second (hf : ContDiff ℝ ∞ f) (p q v : Velocity) :
    D p (D q (fun x => 8 * π * f x ^ 2)) v =
      16 * π * (D p (D q f) v * f v + D p f v * D q f v) := by
  have h := hf.differentiable (by simp) v
  have hq := (smooth_D hf q).differentiable (by simp) v
  rw [reaction_first hf]
  rw [D, fderiv_const_mul (hq.fun_mul h), ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hq h]
  simp only [D, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The full nondivergence right-hand side differentiated twice. -/
theorem leibniz_second (ha : regular (entries σ))
    (ha' : ∀ q, regular (partialEntries q (entries σ)))
    (hf : ContDiff ℝ ∞ f) (p q v : Velocity) :
    D p (D q (fun x => frameLaplacian (σ x) f x + 8 * π * f x ^ 2)) v =
      frameLaplacian (σ v) (D p (D q f)) v + 8 * π * f v * D p (D q f) v +
        secondCommutator σ f p q v := by
  let L := fun x => frameLaplacian (σ x) f x
  let R := fun x => 8 * π * f x ^ 2
  have hL : Differentiable ℝ L := by
    unfold L
    rw [← contract_entries hf]
    exact contract_diff ha hf
  have hR : Differentiable ℝ R := ((hf.differentiable (by simp)).pow 2).const_mul _
  have hL' : Differentiable ℝ (D q L) := by
    have he : D q L = fun y =>
        contract (partialEntries q (entries σ)) f y + contract (entries σ) (D q f) y := by
      unfold L
      rw [← contract_entries hf]
      exact funext fun y => contract_derivative ha hf q y
    rw [he]
    exact (contract_diff (ha' q) hf).add (contract_diff ha (smooth_D hf q))
  have hR' : Differentiable ℝ (D q R) := by
    unfold R
    rw [reaction_first hf]
    exact (((smooth_D hf q).differentiable (by simp)).mul (hf.differentiable (by simp))).const_mul _
  have he : D q (fun x => L x + R x) = fun x => D q L x + D q R x :=
    funext fun x => D_add hL hR q x
  change D p (D q (fun x => L x + R x)) v = _
  rw [he, D_add hL' hR']
  unfold L R
  rw [laplacian_leibniz ha ha' hf, reaction_second hf, secondCommutator]
  ring

end Higher

namespace IsClassicalLandauSolution

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {t : ℝ}

theorem second_commutator (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (ha : regular (entries (σ t))) (ha' : ∀ q, regular (partialEntries q (entries (σ t))))
    (p q v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v) (fun s => D p (D q (u s))) t v =
      secondCommutator (σ t) (u t) p q v := by
  have he := h.ordered_equation hu ht [p,q] v
  simp only [orderedDerivative] at he
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  rw [higherOperator, he, leibniz_second ha ha' hf]
  ring

theorem second_quotient (h : IsClassicalLandauSolution u σ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (ht : 0 < t)
    (hp : ∀ x, 0 < u t x)
    (ha : regular (entries (σ t))) (ha' : ∀ q, regular (partialEntries q (entries (σ t))))
    (p q v : Velocity) :
    higherOperator (σ t v) (8 * π * u t v)
      (fun s x => D p (D q (u s)) x ^ 2 / u s x) t v =
      -2 / u t v * frameQuadratic (σ t v) (higherTheta (u t) (D p (D q (u t))) v) +
      2 / u t v * D p (D q (u t)) v * secondCommutator (σ t) (u t) p q v := by
  have he := h.ordered_quotient hu ht hp [p,q] v
  simp only [orderedDerivative] at he
  rwa [h.second_commutator hu ht ha ha'] at he

end IsClassicalLandauSolution
end FengWangKac
