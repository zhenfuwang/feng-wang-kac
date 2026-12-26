import FengWangKac.InitialBernsteinEvolution
import FengWangKac.MomentCutoff

/-!
# Localizing the residual gradient

The cutoff costs an inverse sixth power of the velocity bracket.
The residual source from the affine subtraction stays bounded because
the weight is at most one.
-/

noncomputable section
open Real Set
open Finset (sum_comm sum_congr sum_nonneg)
open scoped InnerProductSpace ContDiff

namespace FengWangKac.InitialBernstein
open Higher Bernstein Moment

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {t c C K D : ℝ} {χ : Velocity → ℝ}

private theorem absolute_gradient_energy {f : Velocity → ℝ} (hd : Differentiable ℝ (gradient f))
    (S : DiffusionFrame) (v : Velocity) :
    (∑ i, ‖fderiv ℝ (gradient f) v (S i)‖ ^ 2) =
      ∑ j, frameQuadratic S (gradient (fun x => ⟪gradient f x,basis j⟫_ℝ) v) := by
  have he (j : Fin 3) (w : Velocity) :
      ⟪gradient (fun x => ⟪gradient f x,basis j⟫_ℝ) v,w⟫_ℝ =
        ⟪fderiv ℝ (gradient f) v w,basis j⟫_ℝ := by
    rw [gradient_inner]
    exact D_inner_const (hd v) w (basis j)
  simp only [frameQuadratic,he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact (basis_squares _).symm

private theorem weight_algebra {r E X M a y F : ℝ} (hr : 1 ≤ r) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (hX : 0 ≤ X) (hD : 0 < D) (hM : 0 ≤ M) (ha : 0 < a) (ha' : a ≤ 1)
    (hy : y ≤ D / r ^ 6) :
    a / r ^ 6 * (-E / 2 + (M * r ^ 3 * X + F)) + y * X ≤ (M + D) * (X / r ^ 3) + F := by
  have hr0 := zero_lt_one.trans_le hr
  have hbound : a / r ^ 6 ≤ 1 := (div_le_one (by positivity)).mpr
    (ha'.trans (one_le_pow₀ hr))
  have haux := mul_le_of_le_one_left hF hbound
  rw [← add_assoc (-E / 2), mul_add, add_right_comm]
  refine add_le_add ?_ haux

  have hu := mul_le_mul_of_nonneg_left (show -E / 2 + M * r ^ 3 * X ≤ M * r ^ 3 * X by
    linarith only [hE]) (by positivity : 0 ≤ a / r ^ 6)
  refine (add_le_add hu (mul_le_mul_of_nonneg_right hy hX)).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ M * r ^ 3 * X by positivity),
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hr) (show 0 ≤ D * X by positivity)]

theorem localized_evolution (hi : InitialDensity a (u 0)) (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hc : 0 < c) (hK : 0 < K) (hD : 0 < D) (ht : 0 < t)
    (ha : Coefficients (u t) C c) (x v : Velocity) (hu : u t v ≤ K)
    (hχ : ContDiff ℝ ∞ χ) (hx : 0 < χ v) (hm : χ v ≤ 1)
    (he : let φ := weightedCutoff 3 χ
          let S := σ t v
          |frameLaplacian S φ v + 2 * frameBilinear S 0 (gradient φ v)| +
            8 * (frameQuadratic S (gradient φ v) / φ v) ≤ D / bracket v ^ 6) :
    scoreOperator (σ t v) 0 (fun s y => weightedCutoff 3 χ y * gradientSquare (residual u x s) y) t v ≤
      (mainError C c (2*K) + D) * effectiveGradient (residual u x t) v + source a K := by
  have hf : ContDiff ℝ ∞ (residual u x t) := smooth_space (residual_smooth hs x) ht
  have hg := smooth_gradient hf
  have hd := hg.differentiable (by simp)
  have ht' : DifferentiableAt ℝ (fun s => gradientSquare (residual u x s) v) t :=
    (time_gradient_diff (residual_smooth hs x) ht v).hasDerivAt.norm_sq.differentiableAt
  have hb : (1+1 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
  have hw := scoreOperator_weighted (u := fun s => gradientSquare (residual u x s))
    ((weightedCutoff_smooth 3 hχ).of_le hb) (weightedCutoff_pos 3 hx)
    ((hg.norm_sq ℝ).of_le hb) ht' (fun j y => ⟪gradient (residual u x t) y,basis j⟫_ℝ)
    (fun _ => (hd.inner ℝ (differentiable_const _)) v)
    (funext fun _ => (basis_squares _).symm) (absolute_gradient_energy hd _ _)
    (residual_gradient_evolution hi h hs hc ht ha x v hu)
  exact hw.trans (weight_algebra (bracket_ge_one v)
    (sum_nonneg fun _ _ => sq_nonneg _) (by unfold source; positivity) (sq_nonneg _) hD
    (by unfold mainError; positivity) hx hm he)

end FengWangKac.InitialBernstein
