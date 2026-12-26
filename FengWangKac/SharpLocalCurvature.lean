import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From conditional pair estimates to local entropy

For small blocks we sum second differences twice. Large blocks use the
full entropy bound. The estimate is exact for a single label.
-/

noncomputable section
namespace FengWangKac.Sharp

variable {D : ℕ → ℝ} {N k : ℕ} {B C : ℝ}

private theorem sum_curvature (h₀ : D 0 = 0)
    (h₂ : ∀ j : ℕ, j + 2 ≤ k → D (j+2) - 2 * D (j+1) + D j ≤ B) :
    D k - k * D 1 ≤ B * k * (k - 1 : ℝ) / 2 := by
  have hs (i : ℕ) (hi : i + 1 ≤ k) : D (i+1) - D i ≤ D 1 + B * i := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      push_cast
      linarith only [ih (by omega),h₂ i hi]
  suffices h : ∀ i : ℕ, i ≤ k → D i - i * D 1 ≤ B * i * (i - 1 : ℝ) / 2 from h k le_rfl
  intro i hi
  induction i with
  | zero => simp [h₀]
  | succ i ih =>
    push_cast
    linarith only [ih (by omega),hs i hi]

theorem local_entropy_of_curvature (hN : 0 < N) (h₀ : D 0 = 0) (h₁ : 0 ≤ D 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hfull : ∀ i, i ≤ N → D i ≤ B)
    (h₂ : ∀ j : ℕ, 2 * (j+2) ≤ N →
      D (j+2) - 2 * D (j+1) + D j ≤ C / ((N:ℝ) - j)^2)
    (hk : 0 < k) (hkn : k ≤ N) :
    D k - k * D 1 ≤ (8 * B + 2 * C) * k * ((k:ℝ) - 1) / (N:ℝ)^2 := by
  have hn : 0 < (N : ℝ) := by positivity
  have hkp : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hx : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr hkp
  by_cases hsmall : 2 * k ≤ N
  · have ht (j : ℕ) (hj : j + 2 ≤ k) :
        D (j+2) - 2 * D (j+1) + D j ≤ 4 * C / (N:ℝ)^2 := by
      have hu : 2 * (j : ℝ) ≤ N := by exact_mod_cast (show 2*j ≤ N by omega)
      have hv : 0 < (N:ℝ) - j := by linarith
      refine (h₂ j (by omega)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm 4,mul_assoc]
      have hsq : (N:ℝ)^2 ≤ (2 * ((N:ℝ) - j))^2 :=
        pow_le_pow_left₀ hn.le (by linarith) 2
      exact mul_le_mul_of_nonneg_left (by linarith only [hsq]) hC
    refine (sum_curvature h₀ ht).trans ?_
    field_simp
    linarith only [mul_nonneg hB hx]
  by_cases hone : k = 1
  · simp [hone]
  have hk₂ : 2 ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hu : (N : ℝ) ≤ 2 * k := by exact_mod_cast (show N ≤ 2*k by omega)
  have hm : (N:ℝ)^2 ≤ 8 * k * ((k:ℝ) - 1) := by nlinarith
  refine (sub_le_self (D k) (by positivity : 0 ≤ (k : ℝ) * D 1)).trans ((hfull k hkn).trans ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm hB,
    mul_nonneg (mul_nonneg hC (Nat.cast_nonneg k)) hx]

end FengWangKac.Sharp
