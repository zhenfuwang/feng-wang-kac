import FengWangKac.InitialBernsteinData
import FengWangKac.MomentEvolution

/-!
# The two residual inequalities

The linear contribution of the frozen initial gradient to the reaction
term costs only a bounded source. The squared residual retains the full
coercivity of the original density equation.
-/

noncomputable section
open Real Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialBernstein
open Bernstein Moment

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {C c K t : ℝ}

theorem residual_operator (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (x v : Velocity) (hu : u t v ≤ K) :
    |scoreOperator (σ t v) 0 (residual u x) t v| ≤ 8 * π * K ^ 2 := by
  rw [scoreOperator, residual_equation h hs ht, show frameBilinear (σ t v) 0 _ = 0 by
    simp [frameBilinear],add_sub_cancel_left,mul_zero,sub_zero,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.nonneg t ht.le v) hu _) (by positivity)

theorem residual_square_evolution (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (ht : 0 < t) (ha : Coefficients (u t) C c) (x v : Velocity) (hu : u t v ≤ K) :
    scoreOperator (σ t v) 0 (fun s y => residual u x s y * residual u x s y) t v ≤
      -(2*c) * effectiveGradient (residual u x t) v + 16 * π * K ^ 2 * |residual u x t v| := by
  rw [residual_square_equation h hs ht,h.factor t ht,effectiveGradient,gradientSquare]
  have hl := ha.lower v (gradient (residual u x t) v)
  have he : u t v ^ 2 * residual u x t v ≤ K ^ 2 * |residual u x t v| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.nonneg t ht.le v) hu _) (abs_nonneg _))
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl,mul_le_mul_of_nonneg_left he pi_pos.le]

def source (a : InitialBounds) (K : ℝ) := 32 * π * K * slopeBound a ^ 2

private theorem reaction_bound (hi : InitialControl a (u 0))
    (hd : Differentiable ℝ (u t)) (x v : Velocity) (hn : 0 ≤ u t v) (hu : u t v ≤ K) :
    let p := gradient (residual u x t) v
    32 * π * u t v * ⟪gradient (u t) v,p⟫_ℝ ≤
      32 * π * (2*K) * bracket v ^ 3 * ‖p‖ ^ 2 + source a K := by
  let p := gradient (residual u x t) v
  have he : gradient (u t) v = p + gradient (u 0) x := by
    unfold p
    rw [residual_gradient hd, sub_add_cancel]
  have hb : ⟪gradient (u t) v,p⟫_ℝ ≤ 2 * ‖p‖^2 + slopeBound a^2 := by
    rw [he,inner_add_left,real_inner_self_eq_norm_sq]
    have ht := (real_inner_le_norm (gradient (u 0) x) p).trans
      (mul_le_mul_of_nonneg_right (slope_bound hi _) (norm_nonneg _))
    linarith only [ht,sq_nonneg (‖p‖-slopeBound a),sq_nonneg ‖p‖,sq_nonneg (slopeBound a)]
  dsimp only
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 32 * π * u t v)).trans ?_
  have hk : 0 ≤ K := hn.trans hu
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ 32 * π)) (by positivity : 0 ≤ 2 * ‖p‖^2 + slopeBound a^2)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) (bracket_ge_one v))
    (by positivity : 0 ≤ π * K * ‖p‖^2)
  unfold source
  change _ ≤ 32 * π * (2*K) * bracket v ^ 3 * ‖p‖ ^ 2 + _
  linarith only [hh]

theorem residual_gradient_evolution (hi : InitialControl a (u 0))
    (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hc : 0 < c) (ht : 0 < t) (ha : Coefficients (u t) C c)
    (x v : Velocity) (hu : u t v ≤ K) :
    scoreOperator (σ t v) 0 (fun s => gradientSquare (residual u x s)) t v ≤
      -(∑ i, ‖fderiv ℝ (gradient (residual u x t)) v (σ t v i)‖ ^ 2) +
      (mainError C c (2*K) * bracket v ^ 3 * gradientSquare (residual u x t) v + source a K) := by
  have hf : ContDiff ℝ ∞ (residual u x t) := smooth_space (residual_smooth hs x) ht
  have he := absorb ha hc (fderiv ℝ (gradient (residual u x t)) v)
    (hessian_symmetric hf v) (σ t) (h.factor t ht) v (gradient (residual u x t) v)
  have hr := reaction_bound hi ((h.space t ht).differentiable (by simp))
    x v (h.nonneg t ht.le v) hu
  rw [residual_gradient_equation h hs ht ha.diff x v]
  unfold mainError gradientSquare
  linarith only [he,hr]

end FengWangKac.InitialBernstein
