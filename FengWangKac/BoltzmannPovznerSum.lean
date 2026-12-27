import FengWangKac.BoltzmannPovznerPair
import FengWangKac.BoltzmannGeneratorBound

/-! # Summing the partner contributions under the conserved energy constraint -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}
variable {K D : ℝ} {V : Configuration n} {i j : Fin n}

theorem pairs_both_le_sum {A : Fin n → Fin n → ℝ} (ha : ∀ i j, 0 ≤ A i j) :
    pairs (fun i j => A i j + A j i) ≤ ∑ i, ∑ j, A i j := by
  rw [pairs_add]
  unfold pairs
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt.mpr h.le]
  · subst j
    simpa using ha i i
  simp [h,not_lt.mpr h.le]

theorem normalized_projection (hn : 2 ≤ n) (g : Velocity → ℝ) (V : Configuration n) :
    normalization n * pairs (fun i j => g (V i) + g (V j)) = sampleMean g V := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [pair_projection (fun i => g (V i)),normalization,mul_assoc,
    inv_mul_cancel_left₀ (show (n:ℝ)-1 ≠ 0 by linarith)]
  rfl

theorem pairLoad_sum (hb : b.Cutoff) (hR : 1 ≤ R) (γ : ℝ) (V : Configuration n) :
    pairs (fun i j => pairLoad b γ R (‖V i‖^2) (‖V j‖^2)) ≤
      pairFactor b * R^γ * (((n:ℝ) + totalKinetic V) * sampleSum (energyWindow R) V) := by
  let d := fun i j => pairCharge b γ R (‖V i‖^2) (‖V j‖^2)
  refine (pairs_both_le_sum (A := d) (fun i j =>
    charge_nonneg hb (by linarith) (sq_nonneg _) (sq_nonneg _) γ)).trans_eq ?_
  unfold d pairCharge
  simp only [← Finset.mul_sum,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

def povznerFactor (b : Angular) (K : ℝ) := 2 * (1+K) * pairFactor b

theorem normalized_partner (hn : 2 ≤ n) (hK : 0 ≤ K) (he : totalKinetic V ≤ K*n) :
    ((n:ℝ)-1)⁻¹ * (n + totalKinetic V) ≤ 2 * (1+K) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [inv_mul_le_iff₀ (by linarith : (0:ℝ) < n-1)]
  nlinarith

theorem pairLoad_bound (hn : 2 ≤ n) (hb : b.Cutoff) (hR : 1 ≤ R)
    (hK : 0 ≤ K) (he : totalKinetic V ≤ K*n) (γ : ℝ) :
    normalization n * pairs (fun i j => pairLoad b γ R (‖V i‖^2) (‖V j‖^2)) ≤
      povznerFactor b K * R^γ * Bmoment R V := by
  refine (mul_le_mul_of_nonneg_left (pairLoad_sum hb hR γ V) (normalization_pos hn).le).trans ?_
  have ht := (window_sum_bounds R V).1
  have hc := pairFactor_pos hb
  have hu := mul_le_mul_of_nonneg_right (normalized_partner hn hK he)
    (show 0 ≤ pairFactor b * R^γ * (n:ℝ)⁻¹ * sampleSum (energyWindow R) V by positivity)
  unfold normalization povznerFactor Bmoment sampleMean
  linarith only [hu]

end FengWangKac.Boltzmann
