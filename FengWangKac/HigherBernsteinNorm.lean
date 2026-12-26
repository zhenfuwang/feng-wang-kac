import FengWangKac.HigherBernsteinTerms
import FengWangKac.HigherNorm

/-!
# Tensor norms and dissipation at arbitrary order

The dissipation controls each derivative of order m+1 after subtracting
the score times the corresponding derivative of order m. The cubic
ellipticity loss is compatible with the quadratic decay of the first
coefficient derivative.
-/

noncomputable section
open Real Finset
open scoped ContDiff

namespace FengWangKac.HigherBernstein
open Higher Bernstein

/-- Slice-wise assumptions for the order-m estimate. The density bounds
use only derivatives of order strictly below m. -/
structure Bounds (m : ℕ) (A B G P c : ℝ) (f : Velocity → ℝ)
    (σ : Velocity → DiffusionFrame) : Prop where
  a_pos : 0 < A
  b_pos : 0 < B
  g_nonneg : 0 ≤ G
  p_pos : 0 < P
  c_pos : 0 < c
  pos : ∀ v, 0 < f v
  weight : ∀ v, f v * bracket v ≤ B
  score : ∀ v, ‖logGradient f v‖ ≤ G * bracket v
  lower : ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ frameQuadratic (σ v) p
  prior : ∀ j, j < m → ∀ (I : Fin j → Fin 3) v, |orderedD I f v| ≤ P * bracket v ^ j * f v
  regular : Regular m (entries σ)
  coefficient : ∀ j, 0 < j → j ≤ m → ∀ (I : Fin j → Fin 3) i k v,
    |orderedD I (entries σ i k) v| ≤ A / bracket v ^ (j+1)

variable {m : ℕ} {A B G P c : ℝ} {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame}

def scale (m : ℕ) (c : ℝ) (S : DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :=
  √(orderedDissipation m S f v / (c / bracket v ^ 3)) / bracket v ^ 2 +
    √(orderedSquare m f v) / bracket v + bracket v ^ (m-1) * f v

theorem square_nonneg (m : ℕ) (f : Velocity → ℝ) (v : Velocity) :
    0 ≤ orderedSquare m f v := sum_nonneg fun _ _ => sq_nonneg _

theorem dissipation_nonneg (m : ℕ) (S : DiffusionFrame) (f : Velocity → ℝ) (v : Velocity) :
    0 ≤ orderedDissipation m S f v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem ordered_le (I : Fin m → Fin 3) (f : Velocity → ℝ) (v : Velocity) :
    |orderedD I f v| ≤ √(orderedSquare m f v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun J => orderedD J f v ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ I))

theorem word_le {I : Word} (hi : I.length = m) (f : Velocity → ℝ) (v : Velocity) :
    |partialD I f v| ≤ √(orderedSquare m f v) := by
  subst m
  rw [← orderedD_get]
  exact ordered_le _ _ _

namespace Bounds
variable (h : Bounds m A B G P c f σ)

include h in
theorem prior_word {I : Word} (hi : I.length < m) (v : Velocity) :
    |partialD I f v| ≤ P * bracket v ^ I.length * f v := by
  rw [← orderedD_get]
  exact h.prior _ hi _ _

include h in
theorem scale_nonneg (v : Velocity) : 0 ≤ scale m c (σ v) f v := by
  have hv := bracket_pos v
  have hf := h.pos v
  unfold scale
  positivity

include h in
theorem top {I : Word} (hi : I.length = m) (i : Fin 3) (v : Velocity) :
    |D (basis i) (partialD I f) v| ≤
      √(orderedDissipation m (σ v) f v / (c / bracket v ^ 3)) +
      √(orderedSquare m f v) * (G * bracket v) := by
  refine (first_le (partialD I f) v i).trans ?_
  have hh : gradient (partialD I f) v =
      higherTheta f (partialD I f) v + partialD I f v • logGradient f v :=
    (sub_add_cancel _ _).symm
  rw [hh]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have hv := bracket_pos v
    have hc := h.c_pos
    rw [← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ (by positivity), mul_comm]
    apply (h.lower v _).trans
    subst m
    rw [← orderedD_get]
    exact single_le_sum
      (f := fun J => frameQuadratic (σ v) (higherTheta f (orderedD J f) v))
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ I.get)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (word_le hi f v) (h.score v) (norm_nonneg _) (Real.sqrt_nonneg _)

include h in
theorem scale_parts (v : Velocity) :
    √(orderedDissipation m (σ v) f v / (c / bracket v ^ 3)) ≤
      bracket v ^ 2 * scale m c (σ v) f v ∧
    √(orderedSquare m f v) / bracket v ≤ scale m c (σ v) f v ∧
    bracket v ^ (m-1) * f v ≤ scale m c (σ v) f v := by
  have hv := bracket_pos v
  have hf := h.pos v
  unfold scale
  rw [mul_comm (bracket v ^ 2), ← div_le_iff₀ (by positivity : 0 < bracket v ^ 2)]
  exact ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity),
    le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity),
    le_add_of_nonneg_left (by positivity)⟩

end Bounds
end FengWangKac.HigherBernstein
