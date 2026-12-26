import FengWangKac.FluxTailMoment
import FengWangKac.Dissipation
import FengWangKac.FluxLarge

/-!
# Pair estimate for the large-velocity defect

An application of positivity of the Coulomb form absorbs a fraction of the
dissipation. The pair-energy bound and the support constraint reduce the
remaining double sum to the empirical tail energy of Proposition 4.7.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {G H K R ε : ℝ}

theorem coulomb_young (hε : 0 < ε) (z p q : Velocity) :
    -⟪p, coulomb z q⟫_ℝ ≤ ε * ⟪p, coulomb z p⟫_ℝ + ⟪coulomb z q, q⟫_ℝ / (4 * ε) := by
  have hc : coulomb z ((2 * ε) • p + q) = (2 * ε) • coulomb z p + coulomb z q := by
    simp only [coulomb, inner_add_right, real_inner_smul_right, div_eq_mul_inv]
    module
  have hp := coulomb_nonneg z ((2 * ε) • p + q)
  rw [hc] at hp
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right] at hp
  rw [← coulomb_symmetric z q q, real_inner_comm (coulomb z p) q,
    ← coulomb_symmetric z p q] at *
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith

theorem largeFlux_swap (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :
    largeFlux f R w v = -largeFlux f R v w := by
  rw [largeFlux, largeFlux, collisionFlux_swap f v w, mul_comm, smul_neg]

private theorem complement_bounds (R : ℝ) (v w : Velocity) :
    0 ≤ 1 - fluxCutoff R v * fluxCutoff R w ∧ 1 - fluxCutoff R v * fluxCutoff R w ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr ((mul_le_of_le_one_left (fluxCutoff_nonneg R w)
      (fluxCutoff_le_one R v)).trans (fluxCutoff_le_one R w))
  · exact sub_le_self _ (mul_nonneg (fluxCutoff_nonneg R v) (fluxCutoff_nonneg R w))

private theorem largeFlux_young (hε : 0 < ε) (f : Velocity → ℝ) (R : ℝ) (v w p : Velocity) :
    -⟪p, largeFlux f R v w⟫_ℝ ≤ ε * ⟪p, coulomb (v - w) p⟫_ℝ +
      ⟪largeFlux f R v w, logGradient f v - logGradient f w⟫_ℝ / (4 * ε) := by
  obtain ⟨h₀,h₁⟩ := complement_bounds R v w
  rw [largeFlux, real_inner_smul_right, real_inner_smul_left, ← mul_neg, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left
    (coulomb_young hε (v-w) p (logGradient f v - logGradient f w)) h₀).trans ?_
  rw [mul_add]
  exact add_le_add_right (mul_le_of_le_one_left
    (mul_nonneg hε.le (coulomb_nonneg _ _)) h₁) _

private def pairTail (R : ℝ) (v w : Velocity) :=
  velocityTailEnergy R v * bracket w ^ 2 + bracket v ^ 2 * velocityTailEnergy R w

private theorem pairTail_nonneg (R : ℝ) (v w : Velocity) : 0 ≤ pairTail R v w :=
  add_nonneg (mul_nonneg (velocityTailEnergy_nonneg _ _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (velocityTailEnergy_nonneg _ _))

private theorem pairTail_bound (hR : 0 < R) (v w : Velocity) :
    (1 - fluxCutoff R v * fluxCutoff R w) * (bracket v ^ 2 * bracket w ^ 2) /
      (bracket v + bracket w) ≤ pairTail R v w / R := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  by_cases h : R < bracket v ∨ R < bracket w
  · have hsum : R ≤ bracket v + bracket w := by rcases h with h|h <;> linarith
    have htail : bracket v ^ 2 * bracket w ^ 2 ≤ pairTail R v w := by
      unfold pairTail
      rcases h with h|h
      · rw [velocityTailEnergy, if_pos h]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (velocityTailEnergy_nonneg _ _))
      · simp only [show velocityTailEnergy R w = bracket w ^ 2 by rw [velocityTailEnergy, if_pos h]]
        exact le_add_of_nonneg_left (mul_nonneg (velocityTailEnergy_nonneg _ _) (sq_nonneg _))
    exact div_le_div₀ (pairTail_nonneg _ _ _) ((mul_le_of_le_one_left (by positivity) (complement_bounds R v w).2).trans
      htail) hR hsum
  · push Not at h
    rw [fluxCutoff_one h.1, fluxCutoff_one h.2, one_mul, sub_self, zero_mul, zero_div]
    exact div_nonneg (pairTail_nonneg _ _ _) hR.le

def tailPairConstant (G H ε : ℝ) := 4 * G * (3 * G + 5 * H) / (4 * ε)

theorem FluxBounds.tailPairConstant_nonneg (h : FluxBounds f G H) (hε : 0 < ε) :
    0 ≤ tailPairConstant G H ε := by
  have hG := h.gradient_nonneg
  have hH := h.hessian_nonneg
  unfold tailPairConstant
  positivity

private theorem tail_pair_le (h : FluxBounds f G H) (hε : 0 < ε) (hR : 0 < R)
    (v w p : Velocity) :
    -⟪p, largeFlux f R v w⟫_ℝ ≤ ε * ⟪p, coulomb (v-w) p⟫_ℝ +
      (tailPairConstant G H ε / R) * pairTail R v w := by
  refine (largeFlux_young hε f R v w p).trans (add_le_add le_rfl ?_)
  rw [largeFlux, real_inner_smul_left]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (h.pair_energy_le v w)) (complement_bounds R v w).1)
    (by positivity : 0 ≤ 4 * ε)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (pairTail_bound hR v w) (h.tailPairConstant_nonneg hε)
  unfold tailPairConstant at *
  convert hh using 1 <;> ring

/-- The ordered sum of the interaction term after symmetry. -/
def largePairTerm (f : Velocity → ℝ) (R : ℝ) (V p : Configuration N) :=
  (∑ i, ∑ j, -⟪p i - p j, largeFlux f R (V i) (V j)⟫_ℝ) / (2 * (N : ℝ) ^ 2)

private theorem sum_pairTail (R : ℝ) (V : Configuration N) :
    (∑ i, ∑ j, pairTail R (V i) (V j)) = 2 * energy V * velocityTailSum R V := by
  unfold pairTail energy velocityTailSum
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

theorem FluxBounds.largePairTerm_le (h : FluxBounds f G H) (hN : 0 < N)
    (hε : 0 < ε) (hR : 0 < R) {V : Configuration N} (hv : V ∈ lowEnergy K N)
    (p : Configuration N) :
    largePairTerm f R V p ≤ ε * (collisionForm V p / N) +
      (tailPairConstant G H ε * K / R) * (velocityTailSum R V / N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp : (∑ i, ∑ j, -⟪p i - p j, largeFlux f R (V i) (V j)⟫_ℝ) ≤
      ∑ i, ∑ j, (ε * pairCost V p i j + (tailPairConstant G H ε / R) *
        pairTail R (V i) (V j)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => tail_pair_le h hε hR _ _ _
  simp only [sum_add_distrib, ← mul_sum, sum_pairTail] at hp
  have he : energy V ≤ K * N := hv
  have hc := h.tailPairConstant_nonneg hε
  have ht := velocityTailSum_nonneg R V
  rw [largePairTerm, collisionForm_ordered]
  refine (div_le_div_of_nonneg_right hp (by positivity : 0 ≤ 2 * (N : ℝ) ^ 2)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)) ht)
    (show 0 ≤ tailPairConstant G H ε / R by positivity)
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl h₁) (by positivity :
    0 ≤ 2 * (N : ℝ) ^ 2)).trans_eq ?_
  field_simp

end FengWangKac
