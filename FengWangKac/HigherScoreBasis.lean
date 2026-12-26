import FengWangKac.HigherScore

/-!
# Dissipation of the logarithmic gradient controls the Hessian

The coordinate formula is valid under differentiability alone. The
normalized Hessian is the sum of the derivative of the score and its
tensor square. This turns ellipticity at order one into a signed term
at order two.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Higher
open Bernstein

def scoreEntry (f : Velocity → ℝ) (j : Fin 3) (v : Velocity) := ⟪logGradient f v,basis j⟫_ℝ

def scoreEnergy (S : DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ j, frameQuadratic S (gradient (scoreEntry f j) v)

theorem basis_squares (p : Velocity) : ∑ i, ⟪p,basis i⟫_ℝ ^ 2 = ‖p‖ ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  simpa only [basis, e, EuclideanSpace.basisFun_apply, real_inner_comm _ p,
    ← sq, real_inner_self_eq_norm_sq] using e.sum_inner_mul_inner p p

theorem scoreEntry_sum (f : Velocity → ℝ) :
    bernsteinX f = fun v => ∑ j, scoreEntry f j v ^ 2 :=
  funext fun v => (basis_squares (logGradient f v)).symm

variable {f : Velocity → ℝ} {v : Velocity}

theorem scoreEntry_diff (hd : Differentiable ℝ (logGradient f)) (j : Fin 3) :
    Differentiable ℝ (scoreEntry f j) := hd.inner ℝ (differentiable_const _)

theorem scoreEntry_gradient (hd : Differentiable ℝ (logGradient f)) (j : Fin 3) (w : Velocity) :
    ⟪gradient (scoreEntry f j) v,w⟫_ℝ = ⟪logHessian f v w,basis j⟫_ℝ := by
  rw [gradient_inner]
  exact D_inner_const (hd v) w (basis j)

theorem scoreEnergy_eq (hd : Differentiable ℝ (logGradient f)) (S : DiffusionFrame)
    (v : Velocity) :
    scoreEnergy S f v = ∑ i, ‖logHessian f v (S i)‖ ^ 2 := by
  simp only [scoreEnergy, frameQuadratic, scoreEntry_gradient hd]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => basis_squares _

theorem hessianEntry_eq (hf : Differentiable ℝ f) (hp : ∀ x, 0 < f x)
    (hd : Differentiable ℝ (logGradient f)) (i j : Fin 3) (v : Velocity) :
    hessianEntry f (i,j) v = scoreEntry f i v * scoreEntry f j v +
      ⟪gradient (scoreEntry f j) v,basis i⟫_ℝ := by
  have he (j) : D (basis j) f = fun x => f x * scoreEntry f j x := by
    funext x
    rw [← gradient_inner, gradient_eq_density_smul_logGradient hf hp, real_inner_smul_left]
    rfl
  change D (basis i) (D (basis j) f) v / f v = _
  rw [he j, D_mul hf (scoreEntry_diff hd j), he i, gradient_inner, div_eq_iff (hp v).ne']
  ring

theorem ratio_le_score (hf : Differentiable ℝ f) (hp : ∀ x, 0 < f x)
    (hd : Differentiable ℝ (logGradient f)) (v : Velocity) :
    hessianRatio f v ≤ 2 * bernsteinX f v ^ 2 +
      2 * ∑ j, ‖gradient (scoreEntry f j) v‖ ^ 2 := by
  simp only [ratio_eq, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (2 * (scoreEntry f i v ^ 2 * scoreEntry f j v ^ 2) +
        2 * ⟪gradient (scoreEntry f j) v,basis i⟫_ℝ ^ 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [hessianEntry_eq hf hp hd]
      nlinarith only [sq_nonneg (scoreEntry f i v * scoreEntry f j v -
        ⟪gradient (scoreEntry f j) v,basis i⟫_ℝ)]
    _ = _ := by
      rw [sum_comm]
      simp only [scoreEntry_sum, sum_add_distrib, ← mul_sum, ← sum_mul, basis_squares]
      ring

theorem scoreEnergy_lower {S : DiffusionFrame} {c : ℝ}
    (hf : Differentiable ℝ f) (hp : ∀ x, 0 < f x) (hd : Differentiable ℝ (logGradient f))
    (hc : 0 < c) (he : ∀ p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ frameQuadratic S p) :
    c / bracket v ^ 3 * (hessianRatio f v - 2 * bernsteinX f v ^ 2) ≤
      2 * scoreEnergy S f v := by
  have hv := bracket_pos v
  have h₁ : hessianRatio f v - 2 * bernsteinX f v ^ 2 ≤
      2 * ∑ j, ‖gradient (scoreEntry f j) v‖ ^ 2 := by
    linarith only [ratio_le_score hf hp hd v]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ c / bracket v ^ 3)).trans
  rw [mul_left_comm, mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => he _) zero_le_two

end FengWangKac.Higher
