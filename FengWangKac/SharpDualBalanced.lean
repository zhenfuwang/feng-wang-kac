import FengWangKac.SharpDualField
import FengWangKac.SharpGeometryProjection

/-! # Comparing two fields with identical translation and dilation moments -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost

variable {n : ℕ}

def pairing (p C : Configuration n) := ∑ i, ⟪p i,C i⟫_ℝ

def dualCost (V C : Configuration n) := inverseCube V * ∑ j, dualSq (V j) (C j)

theorem dual_nonneg (v z : Velocity) : 0 ≤ dualSq v z :=
  mul_nonneg (bracket_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem dualCost_nonneg (V C : Configuration n) : 0 ≤ dualCost V C :=
  mul_nonneg (inverseCube_nonneg _) (sum_nonneg fun _ _ => dual_nonneg _ _)

theorem finite_cauchy {ι : Type*} [Fintype ι] {a b c : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (h : ∀ i, b i ^ 2 ≤ a i * c i) :
    (∑ i, b i)^2 ≤ (∑ i, a i) * ∑ i, c i := by
  have hu : |∑ i, b i| ≤ ∑ i, √(a i) * √(c i) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← Real.sqrt_mul (ha i),← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (h i)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans ?_
  simpa only [Real.sq_sqrt (ha _),Real.sq_sqrt (hc _)] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => √(a i)) (fun i => √(c i))

theorem projected_bound (V p C : Configuration n) (hn : 0 < n) (he : 0 < ell V) :
    pairing (projected (particleWeights V) V p) C ^ 2 ≤
      7 * collisionForm V p * dualCost V C := by
  let q := projected (particleWeights V) V p
  have h₁ := finite_cauchy (a := fun i => metricSq (V i) (q i))
    (b := fun i => ⟪q i,C i⟫_ℝ) (c := fun i => dualSq (V i) (C i))
    (fun _ => metricSq_nonneg _ _) (fun _ => dual_nonneg _ _) (fun _ => dual_cauchy _ _ _)
  refine h₁.trans ?_
  rw [dualCost,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => dual_nonneg _ _)
  rw [inverseCube,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact coercivity_ell V p hn he

theorem balanced_bound (V p C D : Configuration n) (hn : 0 < n) (he : 0 < ell V)
    (hb : modeSum V C = modeSum V D) :
    (pairing p C - pairing p D)^2 ≤
      14 * collisionForm V p * (dualCost V C + dualCost V D) := by
  let q := projected (particleWeights V) V p
  have hx : pairing p C - pairing q C = pairing p D - pairing q D := by
    simpa only [inner_sub_left,sum_sub_distrib,pairing,q] using parallel_pairing_eq V p C D hb
  rw [show pairing p C - pairing p D = pairing q C - pairing q D by linarith only [hx]]
  have hc : pairing q C ^ 2 ≤ _ := projected_bound V p C hn he
  have hd : pairing q D ^ 2 ≤ _ := projected_bound V p D hn he
  nlinarith only [hc,hd,sq_nonneg (pairing q C + pairing q D)]

end FengWangKac.Sharp.DualFlux
