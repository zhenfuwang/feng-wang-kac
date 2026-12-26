import FengWangKac.SharpGroupBudget
import FengWangKac.SharpGhostSample

/-!
# Projecting a per-label budget onto the primary sample
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {W : α → ℝ} {R : (Fin n → α) × β → ℝ}

def label (W : α → ℝ) (i : Fin n) (z : (Fin n → α) × β) := W (z.1 i)
def total (W : α → ℝ) (B : ℝ) (X : Fin n → α) := B * statistic W univ X

theorem Budget.primary (h : Budget ((law μ n).prod ν) R (label W) C) (hb : 0 ≤ B) :
    Integrable (total W B) (law μ n) ∧
    Integrable (fun X => (∫ t, R (X,t) ∂ν) * total W B X) (law μ n) ∧
    (∫ X, total W B X ∂law μ n) ≤ B * (n*C) ∧
    (∫ X, (∫ t, R (X,t) ∂ν) * total W B X ∂law μ n) ≤ B * (n*C) := by
  have h₁ : Integrable (fun z => total W B z.1) ((law μ n).prod ν) ∧
      (∫ z, total W B z.1 ∂(law μ n).prod ν) ≤ B * (n*C) :=
    Budget.sum_cost h.plain_int h.plain hb
  have h₂ : Integrable (fun z => R z * total W B z.1) ((law μ n).prod ν) ∧
      (∫ z, R z * total W B z.1 ∂(law μ n).prod ν) ≤ B * (n*C) := h.sum_change hb
  obtain ⟨hi,he⟩ := h₁
  obtain ⟨hj,hf⟩ := h₂
  have hg := hj.integral_prod_left
  rw [integral_fun_fst (total (n := n) W B),measureReal_univ_eq_one,one_smul] at he
  rw [integral_prod _ hj] at hf
  simp_rw [integral_mul_const] at hg hf
  exact ⟨hi.of_comp_fst (by exact NeZero.ne _),hg,he,hf⟩

omit [MeasurableSpace α] in
theorem total_scale (W : α → ℝ) (B : ℝ) :
    (total W B : (Fin n → α) → ℝ) = scaleSum (fun _ x => B * W x) := by
  funext X
  simp only [total,statistic,scaleSum,mul_sum]

end FengWangKac.Sharp.Ghost
