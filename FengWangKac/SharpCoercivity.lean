import FengWangKac.Flux
import FengWangKac.SharpTangent
import FengWangKac.Dissipation

/-!
# Coercivity in the anisotropic metric

Both the weighted mass and the sum of the two smaller eigenvalues
are bounded below by c. We use the same weighted affine projection
as in the original estimates.
-/

noncomputable section
open Finset Real
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {N : ℕ} {c : ℝ} (V p : Configuration N)

def metricSq (v y : Velocity) := weight v * (‖y‖ ^ 2 + ‖cross v y‖ ^ 2)

def dualSq (v z : Velocity) := bracket v * (‖z‖ ^ 2 + ⟪v,z⟫_ℝ ^ 2)

theorem tangent_collision (hN : 0 < N) (hm : c ≤ (∑ i, particleWeights V i) / N) :
    c * (∑ i, particleWeights V i *
      ‖cross (centered (particleWeights V) V i) (projected (particleWeights V) V p i)‖ ^ 2)
    ≤ 2 * collisionForm V p := by
  let w := particleWeights V
  let x := centered w V
  let y := projected w V p
  have hw := particleWeights_pos V
  have h := centered_tangent w x y (fun i => (hw i).le) (centered_sum_zero hN hw V)
    (projected_sum_zero hN hw V p)
  have hp : (∑ i, ∑ j, w i * w j * ‖cross (x i - x j) (y i - y j)‖ ^ 2) ≤
      ∑ i, ∑ j, pairCost V p i j := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold x y
    rw [projected_cross]
    exact weighted_cross_le_coulomb (V i) (V j) (p i - p j)
  refine (mul_le_mul_of_nonneg_right hm
    (sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _))).trans ?_
  rw [collisionForm_ordered,div_mul_eq_mul_div,← mul_div_assoc,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (h.trans hp) (Nat.cast_nonneg _)

theorem center_bound (hN : 0 < N) (hc : 0 < c) (hm : c ≤ (∑ i, particleWeights V i) / N) :
    c ≤ 1 ∧ c * ‖weightedMean (particleWeights V) V‖ ≤ 1 := by
  let w := particleWeights V
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have h : c * N ≤ ∑ i, w i := (le_div_iff₀ hn).mp hm
  have hw : 0 < ∑ i, w i := (mul_pos hc hn).trans_le h
  have hv (i : Fin N) : w i ≤ 1 ∧ ‖w i • V i‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (particleWeights_pos V i).le]
    simp only [w,particleWeights,weight]
    have hb := bracket_ge_one (V i)
    have ht : 0 < bracket (V i) ^ 3 := by have := bracket_pos (V i); positivity
    rw [inv_mul_le_iff₀ ht,mul_one]
    exact ⟨inv_le_one_of_one_le₀ (one_le_pow₀ hb),
      (norm_le_bracket _).trans (le_self_pow₀ hb (by decide))⟩
  have hsum : ‖∑ i, w i • V i‖ ≤ (N:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun i _ => (hv i).2)
  constructor
  · apply le_of_mul_le_mul_right _ hn
    exact h.trans (by simpa using sum_le_sum (s := univ) (fun i _ => (hv i).1))
  change c * ‖(∑ i, w i)⁻¹ • ∑ i, w i • V i‖ ≤ 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),← div_eq_inv_mul,
    ← mul_div_assoc,div_le_iff₀ hw,one_mul]
  exact (mul_le_mul_of_nonneg_left hsum hc.le).trans h

private theorem shift_metric (v u y : Velocity) (hc : 0 < c) (hc' : c ≤ 1)
    (hu : c * ‖u‖ ≤ 1) :
    c ^ 2 * metricSq v y ≤ 3 * (weight v * ‖y‖ ^ 2) +
      2 * (weight v * ‖cross (v-u) y‖ ^ 2) := by
  have h (a b : Velocity) : ‖a+b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans (by nlinarith [sq_nonneg (‖a‖-‖b‖)])
  have h₁ := h (cross (v-u) y) (cross u y)
  rw [← LinearMap.add_apply,← map_add,sub_add_cancel] at h₁
  have h₂ : c ^ 2 * ‖cross u y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [cross_norm_sq]
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg _)) hu 2) (sq_nonneg ‖y‖)
    linarith only [hh,mul_nonneg (sq_nonneg c) (sq_nonneg ⟪u,y⟫_ℝ)]
  have hs : c ^ 2 ≤ 1 := by nlinarith
  unfold metricSq
  rw [mul_left_comm, mul_left_comm (3:ℝ),mul_left_comm (2:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_pos v).le
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg c),h₂,
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_right hs (sq_nonneg ‖cross (v-u) y‖)]

/-- The tangential form of the projection estimate, with explicit constant. -/
theorem coercivity (hN : 0 < N) (hc : 0 < c) (hm : c ≤ (∑ i, particleWeights V i) / N)
    (hk : c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V)) :
    c ^ 3 * (∑ i, metricSq (V i) (projected (particleWeights V) V p i)) ≤
      7 * collisionForm V p := by
  obtain ⟨hc',hu⟩ := center_bound V hN hc hm
  have hs := sum_le_sum (s := univ) fun i _ =>
    shift_metric (V i) _ (projected (particleWeights V) V p i) hc hc' hu
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hs
  have ha : c * (∑ i, particleWeights V i * ‖projected (particleWeights V) V p i‖ ^ 2) ≤
      collisionForm V p :=
    (mul_le_mul_of_nonneg_right hk (sum_nonneg fun i _ =>
      mul_nonneg (particleWeights_pos V i).le (sq_nonneg _))).trans (anisotropic_coercivity V p hN)
  have ht := tangent_collision V p hN hm
  simp only [centered_apply,particleWeights] at ha ht hs ⊢
  linarith only [mul_le_mul_of_nonneg_left hs hc.le,ha,ht]

end FengWangKac.Sharp
