import FengWangKac.Dissipation
import Mathlib.Tactic.Module

/-!
# Young inequality for the collision form

Completion of the square in the collision form gives two-sided control
of the mixed term. The scalar estimate bounds the cutoff error by a
constant depending only on the two density bounds on a compact set.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace

namespace FengWangKac

/-- A bound on the density times the square of the entropy derivative
on an interval of positive densities. -/
def localEntropyYoungConstant (d C : ℝ) : ℝ := C * (1 + |log d| + |log C|) ^ 2

namespace KacEntropyYoung

variable {N : ℕ} {d C δ x : ℝ}

def mixed (V q p : Configuration N) : ℝ :=
  (∑ i, ∑ j ∈ Ioi i, ⟪q i - q j, coulomb (V i - V j) (p i - p j)⟫_ℝ) / N

private theorem expand_pair (z p q : Velocity) (a b : ℝ) :
    ⟪a • p + b • q, coulomb z (a • p + b • q)⟫_ℝ =
      a ^ 2 * ⟪p,coulomb z p⟫_ℝ + 2 * a * b * ⟪q,coulomb z p⟫_ℝ +
      b ^ 2 * ⟪q,coulomb z q⟫_ℝ := by
  have hc : coulomb z (a • p + b • q) = a • coulomb z p + b • coulomb z q := by
    simp only [coulomb, inner_add_right, real_inner_smul_right, div_eq_mul_inv]
    module
  have h : ⟪p,coulomb z q⟫_ℝ = ⟪q,coulomb z p⟫_ℝ := by
    rw [coulomb_symmetric,real_inner_comm]
  simp only [hc,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,h]
  ring

theorem expand (V p q : Configuration N) (a b : ℝ) :
    collisionForm V (a • p + b • q) =
      a ^ 2 * collisionForm V p + 2 * a * b * mixed V q p + b ^ 2 * collisionForm V q := by
  simp only [collisionForm,mixed,filter_lt_eq_Ioi,← mul_div_assoc,← add_div,mul_sum,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pairCost,Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub]
  exact expand_pair _ _ _ a b

theorem absorb (hδ : 0 < δ) (V p q : Configuration N) (a b : ℝ) :
    |2 * a * b * mixed V q p| ≤
      δ * a ^ 2 * collisionForm V p + b ^ 2 / δ * collisionForm V q := by
  have h (c : ℝ) := collisionForm_nonneg V ((δ * a) • p + c • q)
  simp only [expand] at h
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h b,h (-b)]

private theorem log_bound (hd : 0 < d) (hl : d ≤ x) (hu : x ≤ C) :
    |log x + 1| ≤ 1 + |log d| + |log C| := by
  rw [abs_le]
  constructor
  · linarith only [log_le_log hd hl,neg_le_abs (log d),abs_nonneg (log C)]
  · linarith only [log_le_log (hd.trans_le hl) hu,le_abs_self (log C),abs_nonneg (log d)]

/-- The inner factor of 1/N is part of the form. The outer factor of
1/N can only reduce the cutoff cost. -/
theorem normalized (hN : 0 < N) (hδ : 0 < δ) (hd : 0 < d)
    (hl : d ≤ x) (hu : x ≤ C) {w : ℝ} (hw : w ∈ Set.Icc 0 1)
    (V p q : Configuration N) (a : ℝ) :
    |w * x * (2 * a * (log x + 1) * mixed V q p) / N| ≤
      δ * (w * a ^ 2 * (collisionForm V p * x / N)) +
      (localEntropyYoungConstant d C / δ) * collisionForm V q := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hx := hd.trans_le hl
  have hwx := mul_nonneg hw.1 hx.le
  have hb : w * x * (log x + 1) ^ 2 / N ≤ localEntropyYoungConstant d C := by
    refine (div_le_self (mul_nonneg hwx (sq_nonneg _)) hN').trans ?_
    refine mul_le_mul ((mul_le_of_le_one_left hx.le hw.2).trans hu) ?_
      (sq_nonneg _) (hx.le.trans hu)
    rw [← sq_abs (log x + 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (log_bound hd hl hu) 2
  rw [abs_div,abs_mul,abs_of_nonneg hwx,Nat.abs_cast]
  calc
    _ ≤ w * x * (δ * a ^ 2 * collisionForm V p +
        (log x + 1) ^ 2 / δ * collisionForm V q) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (absorb hδ V p q a (log x + 1)) hwx) (Nat.cast_nonneg _)
    _ = δ * (w * a ^ 2 * (collisionForm V p * x / N)) +
        (w * x * (log x + 1) ^ 2 / N / δ) * collisionForm V q := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hb hδ.le) (collisionForm_nonneg _ _))

end KacEntropyYoung
end FengWangKac
