import FengWangKac.WeightedContinuumMixedCross
import FengWangKac.WeightedContinuumMixedIBP

/-!
# Cancellation of the projected score moment

Expand each component of the quadratic projection as a sum of monomial
tests. The velocity part of the relative score cancels pointwise and
the remaining tests vanish by integration by parts.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac
namespace Continuum
variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D : ℝ}

theorem Data.mixed_centered_int (h : Data f p D) :
    Integrable (fun v => f v • (‖v‖ ^ 2 • p v - ⟪v,p v⟫_ℝ • v)) := by
  have hc : Continuous (fun v : Velocity => ‖v‖ ^ 2 • p v - ⟪v,p v⟫_ℝ • v) :=
    ((continuous_id.norm.pow 2).smul h.score).sub
      ((continuous_id.inner h.score).smul continuous_id)
  refine h.integrable_weighted (by decide : 3 ≤ 4) hc (M := 2 * D) ?_
  intro v
  have hb := bracket_pos v
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket v) 2
  have h₂ := (abs_real_inner_le_norm v (p v)).trans
    (mul_le_mul (norm_le_bracket v) (h.growth _) (norm_nonneg _) hb.le)
  exact (add_le_add (mul_le_mul h₁ (h.growth _) (norm_nonneg _) (sq_nonneg _))
    (mul_le_mul h₂ (norm_le_bracket v) (norm_nonneg _) ((abs_nonneg _).trans h₂))).trans_eq
    (by ring)

private theorem mixed_component (x y : Velocity) (c : ℝ) (i : Fin 3) :
    (c • (‖x‖ ^ 2 • y - ⟪x,y⟫_ℝ • x)) i =
      ∑ j, (x j * x j * ((y i - x i) * c) - x i * x j * ((y j - x j) * c)) := by
  have he (z : Velocity) : ⟪x,z⟫_ℝ = ∑ j, z j * x j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,← real_inner_self_eq_norm_sq,he,
    sum_mul,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Data.mixed_centered (h : Data f p D) (hd : Differentiable ℝ f)
    (he : ∀ v, p v = logGradient f v + v) (hm : (∫ v, f v • v) = 0) :
    (∫ v, f v • (‖v‖ ^ 2 • p v - ⟪v,p v⟫_ℝ • v)) = 0 := by
  ext i
  have h₁ (j : Fin 3) := h.monomial_score hd he hm j j i
  have h₂ (j : Fin 3) := h.monomial_score hd he hm i j j
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm h.mixed_centered_int
  refine hi.symm.trans ?_
  change (∫ v, (f v • (‖v‖ ^ 2 • p v - ⟪v,p v⟫_ℝ • v)) i) = 0
  simp_rw [mixed_component]
  rw [integral_finset_sum _ (fun j _ => (h₁ j).1.sub' (h₂ j).1)]
  refine sum_eq_zero fun j _ => ?_
  rw [integral_sub (h₁ j).1 (h₂ j).1,(h₁ j).2,(h₂ j).2,sub_zero]

end Continuum

variable {a : InitialBounds} {b : LandauBounds} {u : ℝ → Velocity → ℝ} {t : ℝ}

theorem ClassicalInputs.mixed_centered (h : ClassicalInputs a b u) (ht : 0 < t) :
    (∫ v, u t v • (‖v‖ ^ 2 • maxwellianScore (u t) v -
      ⟪v,maxwellianScore (u t) v⟫_ℝ • v)) = 0 := by
  have hd := (h.space t ht).differentiable (by norm_num)
  exact (h.continuum_data ht).mixed_centered hd
    (logGradient_maxwellian_ratio hd (h.pos t ht.le)) (h.momentum t ht.le)

end FengWangKac
