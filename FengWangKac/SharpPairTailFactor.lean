import FengWangKac.SharpPairTailSquare

/-!
# The exceptional count bound in fourth-power units
-/

noncomputable section
open MeasureTheory Real Finset
open scoped Classical
namespace FengWangKac.Sharp.Pair
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {a : α → ℝ} {b : α × α → ℝ} {r : (Fin m → α) → ℝ} {u A : ℝ}

def tailFactor (q : ℕ) := 72 + 6000 * momentScale (3*q) ^ (q:ℝ)⁻¹

theorem tailFactor_ge (q : ℕ) : 1 ≤ tailFactor q := by
  unfold tailFactor
  have h := Real.rpow_pos_of_pos (momentScale_pos (3*q)) ((q:ℝ)⁻¹)
  linarith only [h]

theorem count_bound {z : ℝ} (hz : 0 ≤ z) (hA : 1 ≤ A) (hz' : z ≤ 18*A) (hq : 0 < q) :
    A * (momentScale (3*q) ^ (q:ℝ)⁻¹ * (z^3 + z ^ (q:ℝ)⁻¹)) + 4*z ≤
      (tailFactor q * A)^4 := by
  have ha := zero_lt_one.trans_le hA
  have h₁ : 1 ≤ 18*A := by linarith
  have h₂ : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have h₃ := (Real.rpow_le_rpow hz hz' (inv_nonneg.mpr (Nat.cast_nonneg q))).trans
    (Real.rpow_le_self_of_one_le h₁ (inv_le_one_of_one_le₀ h₂))
  have h₄ : z ^ 3 + z ^ (q:ℝ)⁻¹ ≤ 6000 * A^3 := by
    linarith only [pow_le_pow_left₀ hz hz' 3,h₃,
      show A ≤ A^3 by simpa using pow_le_pow_right₀ hA (by norm_num : 1 ≤ 3),
      show 0 ≤ A^3 by positivity]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg ha.le
    (Real.rpow_pos_of_pos (momentScale_pos (3*q)) (q:ℝ)⁻¹).le)
  have h₆ : A ≤ A^4 := by simpa using pow_le_pow_right₀ hA (by norm_num : 1 ≤ 4)
  have h₇ : tailFactor q ≤ (tailFactor q)^4 := by
    simpa using pow_le_pow_right₀ (tailFactor_ge q) (by norm_num : 1 ≤ 4)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₇ (by positivity : 0 ≤ A^4))
  unfold tailFactor
  linarith only [h₅,h₆,hz']

theorem cube_cost (hl : Likelihood (law μ m) r u A)
    (hc : Real.HolderConjugate u q) (hm : 2 ≤ m) (hq : 0 < q)
    (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x)
    (hi : Integrable (fun x => Λ (a x) 1) μ) (hd : (m:ℝ) * (∫ x, Λ (a x) 1 ∂μ) ≤ A) :
    (∫ X, r X * countTest (bad a) X ^ 3 ∂law μ m) + 4 * (m * μ.real (bad a)) ≤
      (tailFactor q * A)^4 := by
  have hh := hl.count_cube hc (by omega) hq (bad_measurable ha)
  refine (add_le_add hh le_rfl).trans ?_
  exact count_bound (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    hl.one (exceptional_count ha ha₀ hi hd) hq

end FengWangKac.Sharp.Pair
