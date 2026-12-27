import FengWangKac.BoltzmannPovznerSpeed

/-! # Paying for comparable energies by the energy of the partner -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {x y z w U R L δ γ : ℝ} {p : Pair} {σ : Direction} {b : Angular} {n : ℕ}

def hardTail (γ R x : ℝ) := if 2*R^2 ≤ x then x^(1+γ/2) else 0
def Pmoment (R : ℝ) (V : Configuration n) := sampleMean (fun v => psi R (‖v‖^2)) V
def Tmoment (γ R : ℝ) (V : Configuration n) := sampleMean (fun v => hardTail γ R (‖v‖^2)) V

def pairFactor (b : Angular) := 8 * b.mass / imbalanceCut b
def pairCharge (b : Angular) (γ R x y : ℝ) :=
  pairFactor b * R^γ * ((1+y) * tailEnergy R x)

theorem hardTail_nonneg (γ R : ℝ) (hx : 0 ≤ x) : 0 ≤ hardTail γ R x := by
  rw [hardTail]
  split <;> positivity

theorem hardTail_mono (hγ : 0 < γ) (R : ℝ) (hy : 0 ≤ y) (he : y ≤ x) :
    hardTail γ R y ≤ hardTail γ R x := by
  by_cases h : 2*R^2 ≤ y
  · rw [hardTail,if_pos h,hardTail,if_pos (h.trans he)]
    exact Real.rpow_le_rpow hy he (by positivity)
  rw [hardTail,if_neg h]
  exact hardTail_nonneg γ R (hy.trans he)

theorem Pmoment_nonneg (R : ℝ) (V : Configuration n) : 0 ≤ Pmoment R V :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => psi_nonneg R (sq_nonneg ‖V i‖))

theorem Tmoment_nonneg (γ R : ℝ) (V : Configuration n) : 0 ≤ Tmoment γ R V :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => hardTail_nonneg γ R (sq_nonneg ‖V i‖))

theorem pairFactor_pos (hb : b.Cutoff) : 0 < pairFactor b :=
  div_pos (mul_pos (by norm_num) hb.mass_pos) (imbalanceCut_bounds hb).1

theorem pairFactor_lower (hb : b.Cutoff) : 8 * b.mass ≤ pairFactor b :=
  le_div_self (mul_pos (by norm_num) hb.mass_pos).le (imbalanceCut_bounds hb).1
    ((imbalanceCut_bounds hb).2.trans (by norm_num))

theorem charge_nonneg (hb : b.Cutoff) (hR : 0 < R) (hx : 0 ≤ x) (hy : 0 ≤ y) (γ : ℝ) :
    0 ≤ pairCharge b γ R x y :=
  mul_nonneg (mul_nonneg (pairFactor_pos hb).le (by positivity))
    (mul_nonneg (by positivity) (tailEnergy_bounds R hx).1)

theorem middle_power (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (hx : 0 ≤ x) (hm : x ≤ 2*R^2) : x^(γ/2) ≤ 2*R^γ := by
  refine (Real.rpow_le_rpow hx hm (by positivity : 0 ≤ γ/2)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ R)]
  rw [show ((2:ℕ):ℝ) * (γ/2) = γ by push_cast; ring]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_self_of_one_le (by norm_num) (by linarith)) (by positivity)

theorem middle_charge (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (hl : R^2/2 < x) (hm : x ≤ 2*R^2) (hy : 0 ≤ y) :
    4 * b.mass * (x * x^(γ/2)) ≤ pairCharge b γ R x y := by
  have hx : 0 ≤ x := le_trans (by positivity) hl.le
  have hb' := hb.mass_pos
  rw [pairCharge,tailEnergy,if_pos hl]
  calc
    _ ≤ 4 * b.mass * (x * (2*R^γ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (middle_power hγ hγ' hR hx hm) hx) (by positivity)
    _ = 8 * b.mass * R^γ * (1*x) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (pairFactor_lower hb) (by positivity))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hy) hx) (by positivity)
      (mul_nonneg (pairFactor_pos hb).le (by positivity))

theorem comparable_charge (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (hh : 2*R^2 ≤ x) (hy : imbalanceCut b * x < y) :
    5 * b.mass * (x * x^(γ/2)) ≤ pairCharge b γ R x y := by
  have hx : 1 ≤ x := by nlinarith
  have hb' := hb.mass_pos
  have hc := pairFactor_pos hb
  have hy' : 0 ≤ y := (mul_pos (imbalanceCut_bounds hb).1 (by linarith)).le.trans hy.le
  have hl := (Real.rpow_le_self_of_one_le hx (by linarith : γ/2 ≤ 1))
  have he : pairFactor b * imbalanceCut b = 8*b.mass :=
    div_mul_cancel₀ _ (imbalanceCut_bounds hb).1.ne'
  rw [pairCharge,tailEnergy,if_pos (by nlinarith : R^2/2 < x)]
  calc
    _ ≤ 8 * b.mass * (x * x) := by gcongr; norm_num
    _ = pairFactor b * (imbalanceCut b * x * x) := by rw [← he]; ring
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_right hc.le (Real.one_le_rpow hR hγ.le))
      (mul_le_mul_of_nonneg_right (hy.le.trans (le_add_of_nonneg_left zero_le_one))
        (by linarith)) (by have := (imbalanceCut_bounds hb).1; positivity) (by positivity)

end FengWangKac.Boltzmann
