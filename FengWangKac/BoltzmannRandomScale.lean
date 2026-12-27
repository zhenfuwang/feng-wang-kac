import FengWangKac.BoltzmannPool
import FengWangKac.BoltzmannRowExponential

/-! # A random variance scale and its exponential cost -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def varianceScale (N : ℕ) (A V : ℝ) := 32*(1+A+V/N)
def pairScale (A : ℝ) := linearScale A / 32

theorem varianceScale_pos (hA : 0 ≤ A) (hV : 0 ≤ B) (N : ℕ) :
    0 < varianceScale N A B := by unfold varianceScale; positivity

theorem pairScale_pos (hA : 0 ≤ A) : 0 < pairScale A :=
  div_pos (linearScale_pos hA) (by norm_num)

theorem pairScale_small (hA : 0 ≤ A) : 512*(pairScale A)^2*A ≤ 1 := by
  have h : 0 < 1+A := by positivity
  unfold pairScale linearScale
  field_simp
  nlinarith only [hA,sq_nonneg A]

theorem varianceScale_bound (hN : 2 ≤ N) (hn : n ≤ N) (hA : 0 ≤ A) (hV : 0 ≤ B) :
    (((N:ℝ)-1)⁻¹)^2 * (2*((n:ℝ)^2*A + 2*(n*B + A*N))) ≤ varianceScale N A B := by
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have he : (N:ℝ)^2 * (B/N) = N*B := by field_simp
  have h₁ : (n:ℝ)^2*A ≤ (N:ℝ)^2*A := by gcongr
  have h₂ : A*N ≤ (N:ℝ)^2*A := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [h]) hA
  have hb : 2*((n:ℝ)^2*A + 2*(n*B + A*N)) ≤ (N:ℝ)^2 * (8*(1+A+B/N)) := by
    linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_right hn' hV,
      mul_nonneg (sq_nonneg (N:ℝ)) hA,mul_nonneg hp.le hV,sq_nonneg (N:ℝ)]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  rw [← mul_assoc,varianceScale]
  linarith only [mul_le_mul_of_nonneg_right (normalization_square hN)
    (show 0 ≤ 1+A+B/N by positivity)]

theorem varianceScale_cost (N : ℕ) (hA : 0 ≤ A) (hV : 0 ≤ B) :
    2*pairScale A*√(varianceScale N A B) ≤ 1 + linearScale A / N * B := by
  have ht := pairScale_pos hA
  have he := Real.sq_sqrt (varianceScale_pos hA hV N).le
  have hh : 2*√(varianceScale N A B) ≤ 1 + varianceScale N A B := by
    nlinarith only [he,sq_nonneg (√(varianceScale N A B)-1)]
  refine (show 2*pairScale A*√(varianceScale N A B) =
    pairScale A * (2*√(varianceScale N A B)) by ring).le.trans
    ((mul_le_mul_of_nonneg_left hh ht.le).trans ?_)
  have ha : 0 < 1+A := by positivity
  rw [pairScale,varianceScale]
  have hc : linearScale A * (1+A) = 1/32 := by unfold linearScale; field_simp
  have hlin : linearScale A ≤ 1/32 := by
    linarith only [hc,mul_nonneg (linearScale_pos hA).le hA]
  rw [div_mul_eq_mul_div (linearScale A) (N:ℝ) B, mul_div_assoc]
  linarith only [hc,hlin]

end FengWangKac.Boltzmann.Sums
