import FengWangKac.BoltzmannDimerDecay

/-! # Telescoping the logarithmically weighted cycle sum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}
variable {ι : Type*} [Fintype ι] {J₀ : Set Velocity} {δ₀ : ℝ}

theorem level_step (j : ℕ) :
    1 / ((j:ℝ)+1) ≤ 2 * (level (j+1) - level j) ∧ level (j+1) ≤ 2 * level j := by
  have hp : 0 < (j:ℝ)+1 := by positivity
  have hq : 0 < (j:ℝ)+1+1 := by positivity
  have h₁ := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne',le_sub_iff_add_le,le_div_iff₀ hq] at h₁
  have h₂ := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at h₂
  have h₃ := log_nonneg (show 1 ≤ (j:ℝ)+1 by simp)
  have h₄ := log_le_log hp (show (j:ℝ)+1 ≤ j+1+1 by linarith)
  unfold level
  rw [Nat.cast_succ]
  constructor
  · rw [div_le_iff₀ hp]
    linarith only [h₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr h₄)]
  have h₅ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr h₄)
  linarith only [h₂,h₃,h₅]

theorem reciprocal_step (j : ℕ) :
    (level j ^ 2)⁻¹ / ((j:ℝ)+1) ≤ 4 * ((level j)⁻¹ - (level (j+1))⁻¹) := by
  obtain ⟨hs,hu⟩ := level_step j
  have hp := level_pos j
  have hq := level_pos (j+1)
  have hm : 0 ≤ level (j+1) - level j := by linarith [show 0 < 1 / ((j:ℝ)+1) by positivity]
  calc
    _ = 1 / ((j:ℝ)+1) * (level j ^ 2)⁻¹ := by ring
    _ ≤ 2 * (level (j+1)-level j) * (level j ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hu hm]

theorem cost_step (hB : 0 ≤ B) (hA : 0 ≤ A) (j : ℕ) :
    (B + A / level j ^ 2) / (2*(j:ℝ)+2) ≤
      B * (level (j+1) - level j) + 2*A*((level j)⁻¹ - (level (j+1))⁻¹) := by
  have hh := mul_le_mul_of_nonneg_left (level_step j).1 hB
  have ht := mul_le_mul_of_nonneg_left (reciprocal_step j) hA
  rw [show 2*(j:ℝ)+2 = 2*((j:ℝ)+1) by ring,← div_div,add_div,add_div]
  have e : B / 2 / ((j:ℝ)+1) = B * (1 / ((j:ℝ)+1)) / 2 := by ring
  have e' : A / level j ^ 2 / 2 / ((j:ℝ)+1) =
      A * ((level j ^ 2)⁻¹ / ((j:ℝ)+1)) / 2 := by ring
  rw [e,e']
  linarith only [hh,ht]

theorem penalty_bound (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hc : ∀ j, D.cycle μ j ≤ B + A / level j ^ 2) (n : ℕ) :
    D.penalty μ n ≤ B * log ((n:ℝ)+1) + 2*A := by
  have he (m : ℕ) : D.penalty μ m ≤
      B * (level m - 1) + 2*A*(1-(level m)⁻¹) := by
    induction m with
    | zero => simp [penalty,level]
    | succ j ih =>
      rw [penalty,sum_range_succ]
      refine (add_le_add ih ((div_le_div_of_nonneg_right (hc j) (by positivity)).trans
        (cost_step hB hA j))).trans_eq ?_
      ring
  refine (he n).trans ?_
  rw [show level n - 1 = log ((n:ℝ)+1) by unfold level; ring]
  exact add_le_add (le_refl _) (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (inv_nonneg.mpr (level_pos n).le)))

end Dimer

end Matching

end FengWangKac.Boltzmann
