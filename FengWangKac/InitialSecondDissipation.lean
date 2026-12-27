import FengWangKac.InitialBernsteinEvolution

/-!
# The Hessian dissipation of an affine residual

The residual has the same second derivative as the density. On any
region with a positive density floor, ellipticity therefore gives a
negative multiple of the normalized Hessian square in its evolution.
-/

noncomputable section
open Set Real
open Finset (sum_congr sum_comm sum_le_sum mul_sum)
open scoped ContDiff InnerProductSpace

namespace FengWangKac.InitialSecond
open Bernstein Higher Moment InitialBernstein

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {a : InitialBounds} {t C c K d : ℝ}

theorem dissipation {f : Velocity → ℝ} (hd : Differentiable ℝ (gradient f))
    (S : DiffusionFrame) (v : Velocity)
    (he : ∀ p, c / bracket v^3 * ‖p‖^2 ≤ frameQuadratic S p) :
    c / bracket v^3 * hessianSquare f v ≤ ∑ i, ‖fderiv ℝ (gradient f) v (S i)‖ ^ 2 := by
  have heq (j : Fin 3) (w : Velocity) :
      ⟪gradient (D (basis j) f) v,w⟫_ℝ = ⟪fderiv ℝ (gradient f) v w,basis j⟫_ℝ := by
    rw [show D (basis j) f = fun x => ⟪gradient f x,basis j⟫_ℝ from
      funext fun x => (gradient_inner f x (basis j)).symm,gradient_inner]
    exact D_inner_const (hd v) w (basis j)
  have hs : hessianSquare f v = ∑ j, ‖gradient (D (basis j) f) v‖^2 := by
    unfold hessianSquare secondPartial
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simpa only [gradient_inner] using basis_squares (gradient (D (basis j) f) v)
  rw [hs,mul_sum]
  refine (sum_le_sum (s := Finset.univ) (fun j _ => he (gradient (D (basis j) f) v))).trans_eq ?_
  simp only [frameQuadratic,heq]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => basis_squares _

theorem dissipation_ratio {f : Velocity → ℝ} (hd : Differentiable ℝ (gradient f))
    (S : DiffusionFrame) (v : Velocity) (hc : 0 < c) (hd' : 0 < d) (hf : d ≤ f v)
    (he : ∀ p, c / bracket v^3 * ‖p‖^2 ≤ frameQuadratic S p) :
    c*d^2 * (hessianRatio f v / bracket v^4) ≤ ∑ i, ‖fderiv ℝ (gradient f) v (S i)‖ ^ 2 := by
  have hv := bracket_pos v
  have hp := hd'.trans_le hf
  have hh := hessian_nonneg f v
  refine le_trans ?_ (dissipation hd S v he)
  calc
    _ ≤ c * (f v)^2 * (hessianRatio f v / bracket v^4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le hf _) hc.le)
        (by unfold hessianRatio; positivity)
    _ = c / bracket v^4 * hessianSquare f v := by unfold hessianRatio; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_right₀ (bracket_ge_one v) (by decide))) hh

def residualEnergy (u : ℝ → Velocity → ℝ) (y : Velocity) (t : ℝ) :=
  gradientSquare (residual u y t)

theorem residual_operator_bound (hi : InitialControl a (u 0))
    (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hc : 0 < c) (ht : 0 < t) (ha : Coefficients (u t) C c)
    (y v : Velocity) (hd : 0 < d) (hlo : d ≤ u t v) (hu : u t v ≤ K) :
    scoreOperator (σ t v) 0 (residualEnergy u y) t v ≤
      -(c*d^2) * (hessianRatio (u t) v / bracket v^4) +
      (mainError C c (2*K) * bracket v^3 * residualEnergy u y t v + source a K) := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  refine (residual_gradient_evolution hi h hs hc ht ha y v hu).trans (add_le_add ?_ le_rfl)
  rw [residual_gradient (hf.differentiable (by simp)), fderiv_sub_const, neg_mul]
  refine neg_le_neg (dissipation_ratio ((smooth_gradient hf).differentiable (by simp))
    _ _ hc hd hlo ?_)
  intro p
  rw [h.factor t ht]
  exact ha.lower _ _

end FengWangKac.InitialSecond
