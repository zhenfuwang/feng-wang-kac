import FengWangKac.SharpDualIdentity

/-! # Uniform domination of the score action in the regularization parameter -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux.Split

variable {N n m : ℕ} {e : Split N n m} {ε : ℝ}
  {P : Configuration N → ℝ} {S : Configuration N → Configuration N}
  {q : Configuration n → AffineMode} {z : AffineMode} {w : Configuration n → ℝ}

def scoreMajor (e : Split N n m) (P : Configuration N → ℝ)
    (S : Configuration N → Configuration N) (q : Configuration n → AffineMode)
    (V : Configuration N) :=
  (∑ j, (((ell (active e V))⁻¹)^4 * P V + ‖q (passive e V)‖^4 * P V +
    ‖S V (right e j)‖^2 * P V)) / m

theorem scoreMajor_integrable
    (he : Integrable (fun V => ((ell (active e V))⁻¹)^4 * P V))
    (hq : Integrable (fun V => ‖q (passive e V)‖^4 * P V))
    (hs : ∀ i, Integrable (fun V => ‖S V i‖^2 * P V)) :
    Integrable (scoreMajor e P S q) :=
  (integrable_finset_sum _ fun j _ => (he.add'' hq).add'' (hs (right e j))).div_const _

private theorem cubic_bound (x y a : ℝ) : y * (a * x) ≤ x ^ 4 + y ^ 4 + a ^ 2 := by
  nlinarith only [sq_nonneg (x*y-a),sq_nonneg (x^2-y^2),sq_nonneg (x^2),
    sq_nonneg (y^2),sq_nonneg a]

theorem scoreMajor_bound (hε : 0 ≤ ε) (V : Configuration N)
    (he : 0 < ell (active e V)) (hp : 0 ≤ P V)
    (hw : ∀ X, |w X| ≤ ‖q X‖) (hz : ‖z‖ = 1) (S : Configuration N → Configuration N) :
    ‖w (passive e V) * scorePair e S ε (fun _ => z) V * P V‖ ≤ scoreMajor e P S q V := by
  rw [scorePair_eq,← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul,
    norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _),scoreMajor]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum ?_)) (by positivity)
  intro j _
  have hd : ‖direction e ε z j V‖ ≤ (ell (active e V))⁻¹ := by
    have hx := (direction_size (ε := ε) e V z j).trans
      (((regInv ε (active e V)).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (norm_regInv_le hε he) (norm_nonneg z)))
    rw [hz,mul_one] at hx
    exact (le_mul_of_one_le_left (norm_nonneg _) (bracket_ge_one _)).trans hx
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs (w _),← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul (hw _)
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    (norm_nonneg _) (norm_nonneg _)).trans (cubic_bound _ _ _)) hp

end FengWangKac.Sharp.DualFlux.Split
