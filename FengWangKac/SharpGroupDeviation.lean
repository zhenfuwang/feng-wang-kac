import FengWangKac.SharpGroupColumns
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Recovering the centered group cost from a vector deviation
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : α × α → E} {L : β → ℝ}

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem columns_value (U : α × α → E) (L : β → ℝ)
    (X : Fin n → α) (z : (Fin m → α) × β) (j : Fin m) :
    value (columns U L n m z) X j = L z.2 • ∑ i, U (X i,z.1 j) := by
  rw [Finset.smul_sum]
  exact map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m => E) j)
    (fun i => columns U L n m z i (X i)) univ

variable [IsProbabilityMeasure μ] [CompleteSpace E]

omit [MeasurableSpace β] in
theorem columns_deviation (hi : ∀ y, Integrable (fun x => U (x,y)) μ) (L : β → ℝ)
    (X : Fin n → α) (z : (Fin m → α) × β) (j : Fin m) :
    deviation μ (columns U L n m) X z j = L z.2 • rowSum μ U X (z.1 j) := by
  have he (i : Fin m) : Integrable (fun Y => value (columns U L n m z) Y i) (law μ n) := by
    simp_rw [columns_value]
    exact (repeated_integrable (hi (z.1 i)) n).smul (L z.2)
  rw [deviation,PiLp.sub_apply,eval_integral_piLp he j]
  simp_rw [columns_value]
  rw [integral_smul,← smul_sub,rowSum_eq (hi (z.1 j))]
  rfl

omit [MeasurableSpace β] in
theorem columns_square (hi : ∀ y, Integrable (fun x => U (x,y)) μ) (L : β → ℝ)
    (X : Fin n → α) (z : (Fin m → α) × β) :
    ‖deviation μ (columns U L n m) X z‖^2 = block μ U X z.1 * L z.2^2 := by
  rw [PiLp.norm_sq_eq_of_L2,block,sum_mul]
  exact sum_congr rfl fun j _ => by
    rw [columns_deviation hi,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm]

end FengWangKac.Sharp.Ghost
