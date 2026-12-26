import FengWangKac.MomentAbsorption
import FengWangKac.HigherScoreBasis
import FengWangKac.HigherWeighted
import FengWangKac.HigherCutoffBasic

/-!
# Local absolute gradient and density inequalities

The velocity weight converts the cubic loss of ellipticity to the
same inverse cubic power that occurs in the density dissipation.
-/

noncomputable section
open Real Set
open Finset (sum_comm sum_congr sum_nonneg)
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Moment
open Higher Bernstein

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {t c C K D : ℝ} {χ : Velocity → ℝ}

def mainError (C c K : ℝ) := 3 * (C ^ 2 / c) + 32 * π * K

def effectiveGradient (f : Velocity → ℝ) (v : Velocity) :=
  gradientSquare f v / bracket v ^ 3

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

theorem gradient_evolution (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hc : 0 < c) (hK : 0 < K) (ht : 0 < t) (ha : Coefficients (u t) C c)
    (v : Velocity) (hu : u t v ≤ K) :
    scoreOperator (σ t v) 0 (fun s => gradientSquare (u s)) t v ≤
      -(∑ i, ‖fderiv ℝ (gradient (u t)) v (σ t v i)‖ ^ 2) +
      mainError C c K * bracket v ^ 3 * gradientSquare (u t) v := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have he := absorb ha hc (fderiv ℝ (gradient (u t)) v)
    (hessian_symmetric hf v) (σ t) (h.factor t ht) v (gradient (u t) v)
  have hk := hu.trans (le_mul_of_one_le_right hK.le (one_le_pow₀ (n := 3) (bracket_ge_one v)))
  rw [h.gradientSquare_equation hs ht ha.diff v]
  unfold mainError gradientSquare
  linarith only [he,mul_le_mul_of_nonneg_right hk
    (mul_nonneg pi_pos.le (sq_nonneg ‖gradient (u t) v‖))]

theorem density_evolution (h : IsClassicalLandauSolution u σ) (ht : 0 < t)
    (ha : Coefficients (u t) C c) (v : Velocity) (hu : u t v ≤ K) :
    scoreOperator (σ t v) 0 (fun s x => u s x * u s x) t v ≤
      -(2 * c) * effectiveGradient (u t) v + 16 * π * K ^ 3 := by
  rw [h.square_equation ht v,h.factor t ht,effectiveGradient,gradientSquare]
  have hl := ha.lower v (gradient (u t) v)
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h.nonneg t ht.le v) hu 3) pi_pos.le]

private theorem weight_algebra {r E X M a y : ℝ} (hr : 1 ≤ r) (hE : 0 ≤ E)
    (hX : 0 ≤ X) (hD : 0 < D) (hM : 0 ≤ M) (ha : 0 < a) (ha' : a ≤ 1)
    (hy : y ≤ D / r ^ 6) :
    a / r ^ 6 * (-E / 2 + M * r ^ 3 * X) + y * X ≤ (M + D) * (X / r ^ 3) := by
  have hr' := zero_lt_one.trans_le hr
  have hu := mul_le_mul_of_nonneg_left (show -E / 2 + M * r ^ 3 * X ≤ M * r ^ 3 * X by
    linarith only [hE]) (by positivity : 0 ≤ a / r ^ 6)
  refine (add_le_add hu (mul_le_mul_of_nonneg_right hy hX)).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ M * r ^ 3 * X by positivity),
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hr) (show 0 ≤ D * X by positivity)]

theorem localized_evolution (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hc : 0 < c) (hK : 0 < K) (hD : 0 < D) (ht : 0 < t)
    (ha : Coefficients (u t) C c) (v : Velocity) (hu : u t v ≤ K)
    (hχ : ContDiff ℝ ∞ χ) (hx : 0 < χ v) (hm : χ v ≤ 1)
    (he : let φ := weightedCutoff 3 χ
          let S := σ t v
          |frameLaplacian S φ v + 2 * frameBilinear S 0 (gradient φ v)| +
            8 * (frameQuadratic S (gradient φ v) / φ v) ≤ D / bracket v ^ 6) :
    scoreOperator (σ t v) 0 (fun s x => weightedCutoff 3 χ x * gradientSquare (u s) x) t v ≤
      (mainError C c K + D) * effectiveGradient (u t) v := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hs ht
  have hg := smooth_gradient hf
  have hd := hg.differentiable (by simp)
  have ht' : DifferentiableAt ℝ (fun s => gradientSquare (u s) v) t :=
    (time_gradient_diff hs ht v).hasDerivAt.norm_sq.differentiableAt
  have hb : (1+1 : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top)
  have hw := scoreOperator_weighted (u := fun s => gradientSquare (u s))
    ((weightedCutoff_smooth 3 hχ).of_le hb) (weightedCutoff_pos 3 hx)
    ((hg.norm_sq ℝ).of_le hb) ht' (fun j x => ⟪gradient (u t) x,basis j⟫_ℝ)
    (fun _ => (hd.inner ℝ (differentiable_const _)) v)
    (funext fun _ => (basis_squares _).symm) (absolute_gradient_energy hd _ _)
    (gradient_evolution h hs hc hK ht ha v hu)
  exact hw.trans (weight_algebra (bracket_ge_one v)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _) hD
    (by unfold mainError; positivity) hx hm he)

end FengWangKac.Moment
