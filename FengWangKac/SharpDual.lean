import FengWangKac.SharpCoercivity

/-!
# The dual anisotropic norm

The inverse of the tangential weight matrix applied to z is the
bracket times the sum of z and its unnormalized radial projection.
-/

noncomputable section
open Finset Real
open scoped InnerProductSpace

namespace FengWangKac.Sharp

def liftDual (v z : Velocity) := bracket v • (z + ⟪v,z⟫_ℝ • v)

def metricPair (v p q : Velocity) :=
  weight v * (⟪p,q⟫_ℝ + ⟪cross v p,cross v q⟫_ℝ)

theorem metricPair_lift (v p z : Velocity) :
    metricPair v p (liftDual v z) = ⟪p,z⟫_ℝ := by
  have hb := bracket_pos v
  rw [metricPair,liftDual,map_smul,map_add,map_smul,cross_self_eq_zero,smul_zero,add_zero,
    real_inner_smul_right,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    cross_inner,real_inner_self_eq_norm_sq,weight]
  rw [show (bracket v)^3 = bracket v * (1 + ‖v‖ ^ 2) by rw [← bracket_sq]; ring]
  have hn : 0 < 1 + ‖v‖ ^ 2 := by positivity
  field_simp
  ring

theorem metricSq_lift (v z : Velocity) :
    metricSq v (liftDual v z) = dualSq v z := by
  unfold metricSq
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  change metricPair v (liftDual v z) (liftDual v z) = _
  rw [metricPair_lift,liftDual,real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,
    real_inner_smul_left,dualSq,sq ⟪v,z⟫_ℝ]

theorem metricSq_nonneg (v p : Velocity) : 0 ≤ metricSq v p :=
  mul_nonneg (weight_pos v).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem metricSq_expand (v p q : Velocity) (a : ℝ) :
    metricSq v (a • p + q) =
      a ^ 2 * metricSq v p + 2 * a * metricPair v p q + metricSq v q := by
  simp only [metricSq,metricPair,map_add,map_smul,norm_add_sq_real,norm_smul,mul_pow,
    real_inner_smul_left,Real.norm_eq_abs,sq_abs]
  ring

theorem anisotropic_young {a : ℝ} (ha : 0 < a) (v p z : Velocity) :
    -⟪p,z⟫_ℝ ≤ a * metricSq v p + 1 / (4 * a) * dualSq v z := by
  have h := metricSq_nonneg v ((2*a) • p + liftDual v z)
  rw [metricSq_expand,metricPair_lift,metricSq_lift] at h
  field_simp
  linarith only [h]

theorem projected_pairing {N : ℕ} (V p C : Configuration N) (hN : 0 < N) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hm : c ≤ (∑ i, particleWeights V i) / N)
    (hk : c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V)) :
    -(∑ i, ⟪p i, projectedTest V C i⟫_ℝ) ≤ ε * collisionForm V p +
      1 / (4 * (ε / 7 * c ^ 3)) * ∑ i, dualSq (V i) (C i) := by
  obtain ⟨h₁,h₂⟩ := projectedTest_pairings V p C hN
  rw [h₁,h₂,← sum_neg_distrib]
  have ha : 0 < ε / 7 * c ^ 3 := by positivity
  have h := sum_le_sum (s := univ) fun i _ => anisotropic_young ha (V i)
    (projected (particleWeights V) V p i) (C i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  refine h.trans (add_le_add ?_ le_rfl)
  linarith only [mul_le_mul_of_nonneg_left (coercivity V p hN hc hm hk) hε.le]

end FengWangKac.Sharp
