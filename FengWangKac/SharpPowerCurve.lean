import Mathlib.Analysis.Calculus.Deriv.Inv
import FengWangKac.FiniteTime
import Mathlib.Tactic.FieldSimp

/-!
# Moving and fixed exponents for the global Landau power estimate

The reciprocal gap from one decays exponentially in time. Its explicit
solution leaves a positive gap between the moving exponent and the fixed
one on each finite time interval.
-/

noncomputable section

open Real Set

namespace FengWangKac.Sharp

def movingPower (C p₀ t : ℝ) := 1 / (1 - (1 - 1 / p₀) * exp (-C * t))

def fixedPower (C p₀ T : ℝ) := (1 + movingPower C p₀ T) / 2

variable {C p₀ t T : ℝ}

theorem movingPower_zero (C p₀ : ℝ) : movingPower C p₀ 0 = p₀ := by
  simp [movingPower]

private theorem powerDenom_lower (hC : 0 ≤ C) (hp : 1 < p₀) (ht : 0 ≤ t) :
    1 / p₀ ≤ 1 - (1 - 1 / p₀) * exp (-C * t) := by
  have h : 1 / p₀ < 1 := (div_lt_one (by linarith : 0 < p₀)).mpr hp
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC) ht)
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h.le) he]

theorem one_lt_movingPower (hC : 0 ≤ C) (hp : 1 < p₀) (ht : 0 ≤ t) :
    1 < movingPower C p₀ t := by
  have hp' : 0 < p₀ := by linarith
  have hd := (one_div_pos.mpr hp').trans_le (powerDenom_lower hC hp ht)
  rw [movingPower, lt_div_iff₀ hd, one_mul]
  have h := sub_pos.mpr ((div_lt_one hp').mpr hp)
  exact sub_lt_self _ (mul_pos h (exp_pos _))

theorem movingPower_antitone (hC : 0 ≤ C) (hp : 1 < p₀) :
    AntitoneOn (movingPower C p₀) (Ici 0) := by
  intro s hs t _ hst
  have hp' : 0 < p₀ := by linarith
  apply one_div_le_one_div_of_le ((one_div_pos.mpr hp').trans_le (powerDenom_lower hC hp hs))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hC)))
    (sub_nonneg.mpr ((div_lt_one hp').mpr hp).le)) _

theorem movingPower_le (hC : 0 ≤ C) (hp : 1 < p₀) (ht : 0 ≤ t) :
    movingPower C p₀ t ≤ p₀ :=
  (movingPower_antitone hC hp left_mem_Ici ht ht).trans_eq (movingPower_zero C p₀)

theorem movingPower_deriv (hC : 0 ≤ C) (hp : 1 < p₀) (ht : 0 ≤ t) :
    HasDerivAt (movingPower C p₀) (-C * movingPower C p₀ t * (movingPower C p₀ t - 1)) t := by
  have hp' : 0 < p₀ := by linarith
  have hd := (one_div_pos.mpr hp').trans_le (powerDenom_lower hC hp ht)
  have he := (((hasDerivAt_id' t).const_mul (-C)).exp.const_mul (1 - 1 / p₀)).const_sub 1
  unfold movingPower
  convert (hasDerivAt_const t (1 : ℝ)).div he hd.ne' using 1
  dsimp only
  generalize 1 - 1 / p₀ = b at hd ⊢
  generalize exp (-C * t) = e at hd ⊢
  field_simp [hd.ne']
  ring

theorem fixedPower_gap (hC : 0 ≤ C) (hp : 1 < p₀) (ht : t ∈ Icc 0 T) :
    1 < fixedPower C p₀ T ∧ fixedPower C p₀ T - 1 ≤ movingPower C p₀ t - fixedPower C p₀ T ∧
      fixedPower C p₀ T ≤ p₀ := by
  have hT := ht.1.trans ht.2
  have hm := movingPower_antitone hC hp (show t ∈ Ici 0 from ht.1) hT ht.2
  have h := one_lt_movingPower hC hp hT
  have h' := movingPower_le hC hp hT
  unfold fixedPower
  constructor
  · linarith
  constructor <;> linarith

end FengWangKac.Sharp
