import FengWangKac.HigherNorm
import FengWangKac.HigherWeights
import FengWangKac.Defect

/-!
# Absorption of the order-two commutators

The square root of the full weighted dissipation controls each gradient
in the third derivatives. One application of Young's inequality absorbs
all nine ordered-pair contributions simultaneously.
-/

noncomputable section
open Real Finset
open scoped ContDiff InnerProductSpace

namespace FengWangKac
open Higher Bernstein

/-- Slice-wise coefficient and density bounds for the second derivative
estimate. None of the conditions differentiates the frame itself. -/
structure HigherBounds (A B G c : ℝ) (f : Velocity → ℝ) (σ : Velocity → DiffusionFrame) : Prop where
  a_pos : 0 < A
  b_pos : 0 < B
  g_nonneg : 0 ≤ G
  c_pos : 0 < c
  pos : ∀ v, 0 < f v
  weight : ∀ v, f v * bracket v ≤ B
  score : ∀ v, ‖logGradient f v‖ ≤ G * bracket v
  lower : ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ frameQuadratic (σ v) p
  diff : regular (entries σ)
  diff' : ∀ q, regular (partialEntries q (entries σ))
  first : ∀ v k i j, |partialEntries (basis k) (entries σ) i j v| ≤ A / bracket v ^ 2
  second : ∀ v k l i j,
    |partialEntries (basis k) (partialEntries (basis l) (entries σ)) i j v| ≤ A / bracket v ^ 3

/-- Pairing of the Hessian with the full order-two commutator. -/
def secondRemainder (σ : Velocity → DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :=
  ∑ i, ∑ j, secondPartial f i j v * secondCommutator σ f (basis i) (basis j) v

namespace HigherBounds
variable {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame} {A B G c : ℝ}

private theorem reaction (h : HigherBounds A B G c f σ)
    (hf : ContDiff ℝ ∞ f) (v : Velocity) (i j : Fin 3) :
    |8 * π * (f v * secondPartial f i j v + 2 * D (basis i) f v * D (basis j) f v)| ≤
      8 * π * (B * (√(hessianSquare f v) / bracket v + 2 * G ^ 2 * (bracket v * f v))) := by
  have hp := h.pos v
  have hgrad (k : Fin 3) : |D (basis k) f v| ≤ f v * (G * bracket v) := by
    apply (first_le f v k).trans
    rw [gradient_eq_density_smul_logGradient (hf.differentiable (by simp)) h.pos,
      norm_smul, Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left (h.score v) hp.le
  rw [abs_mul, abs_of_pos (show 0 < 8 * π by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_add_le _ _).trans
  apply le_trans _ (reaction_le (G := G) (bracket_ge_one v) hp.le (Real.sqrt_nonneg _) (h.weight v))
  rw [abs_mul, abs_of_pos hp, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  exact add_le_add (mul_le_mul_of_nonneg_left (second_le f v i j) hp.le)
    (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad i) zero_le_two) (hgrad j) (abs_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans (hgrad i))))

theorem commutator (h : HigherBounds A B G c f σ)
    (hf : ContDiff ℝ ∞ f) (v : Velocity) (i j : Fin 3) :
    |secondCommutator σ f (basis i) (basis j) v| ≤ factor A B G *
      (√(secondDissipation (σ v) f v / (c / bracket v ^ 3)) / bracket v ^ 2 +
        √(hessianSquare f v) / bracket v + bracket v * f v) := by
  rw [secondCommutator, ← frozen_entries (smooth_D hf _), ← frozen_entries (smooth_D hf _),
    ← frozen_entries hf, frozen_diff h.diff, frozen_diff h.diff,
    frozen_diff h.diff, frozen_diff (h.diff' _)]
  have h₁ (k l : Fin 3) := frozen_bound (f := D (basis l) f) (h.first v k)
    (fun r s => third_le h.c_pos (h.lower v) (h.score v) r s l)
  have h₂ := frozen_bound (f := f) (h.second v i j) (second_le f v)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (h₁ i j) (h₁ j i))) h₂))
    (h.reaction hf v i j)).trans ?_)
  exact combine (bracket_ge_one v) (h.pos v).le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    h.a_pos.le h.b_pos.le h.g_nonneg

theorem remainder (h : HigherBounds A B G c f σ) (hf : ContDiff ℝ ∞ f) (v : Velocity) :
    2 * secondRemainder σ f v ≤ secondDissipation (σ v) f v +
      cost (factor A B G) c * (hessianSquare f v / bracket v + bracket v ^ 3 * f v ^ 2) := by
  let T := √(secondDissipation (σ v) f v / (c / bracket v ^ 3))
  let X := √(hessianSquare f v)
  let C := factor A B G
  let Y := C * (T / bracket v ^ 2 + X / bracket v + bracket v * f v)
  have hp := h.c_pos
  have hv := bracket_pos v
  have hc : 0 < C := factor_pos h.a_pos h.b_pos h.g_nonneg
  have hs := secondDissipation_nonneg (σ v) f v
  have ht : c / bracket v ^ 3 * T ^ 2 = secondDissipation (σ v) f v := by
    unfold T
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  have hx : X ^ 2 = hessianSquare f v := Real.sq_sqrt (hessian_nonneg f v)
  calc
    _ ≤ 2 * ∑ _i : Fin 3, ∑ _j : Fin 3, X * Y := by
      unfold secondRemainder
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (second_le f v i j) (h.commutator hf v i j) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = 9 * (2 * X * Y) := by simp; ring
    _ ≤ c / bracket v ^ 3 * T ^ 2 + cost C c * (X ^ 2 / bracket v + bracket v ^ 3 * f v ^ 2) :=
      absorb hv hc hp
    _ = _ := by rw [ht, hx]

end HigherBounds
end FengWangKac
