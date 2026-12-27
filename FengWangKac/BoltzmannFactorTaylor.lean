import FengWangKac.BoltzmannFactorBounds
import FengWangKac.BoltzmannSoftTaylor

/-! # Taylor control by the two endpoints of the gain displacement -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

open Metric

namespace FactorBounds

theorem linear (h : FactorBounds P a Λ) (y z : Velocity) :
    |fderiv ℝ P y z| ≤ Λ * veil a y * ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ P y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.derivative y) (norm_nonneg _))

theorem small_remainder (h : FactorBounds P a Λ) (y : Velocity) (hz : ‖z‖ ≤ 1) :
    |P (y+z) - P y - fderiv ℝ P y z| ≤ Λ * veil a y * ‖z‖^2 := by
  have hd := (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hx : y ∈ closedBall y ‖z‖ := mem_closedBall_self (norm_nonneg _)
  have hb (w : Velocity) (hw : w ∈ closedBall y ‖z‖) :
      ‖fderiv ℝ P w - fderiv ℝ P y‖ ≤ Λ * veil a y * ‖z‖ := by
    have hf (u : Velocity) (hu : u ∈ closedBall y ‖z‖) :
        ‖fderiv ℝ (fderiv ℝ P) u‖ ≤ Λ * veil a y :=
      h.second y u (by rw [norm_sub_rev,← dist_eq_norm]; exact (mem_closedBall.mp hu).trans hz)
    have hh := (convex_closedBall y ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hd u) hf hx hw
    exact hh.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact mem_closedBall.mp hw)
      (mul_nonneg h.pos.le (veil_pos _ _).le))
  have ht := (convex_closedBall y ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => h.smooth.differentiable (by norm_num) w) hb hx
    (by simp [mem_closedBall,dist_eq_norm] : y+z ∈ closedBall y ‖z‖)
  rwa [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc (Λ * veil a y),← sq] at ht

theorem remainder (h : FactorBounds P a Λ) (y z : Velocity) :
    |P (y+z) - P y - fderiv ℝ P y z| ≤ 2*Λ * (veil a y + veil a (y+z)) * ‖z‖^2 := by
  have hl := h.pos
  have hp := veil_pos a y
  have hq := veil_pos a (y+z)
  by_cases hz : ‖z‖ ≤ 1
  · refine (h.small_remainder y hz).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith [mul_pos hl hp,mul_pos hl hq]
  have he : 1 ≤ ‖z‖ := le_of_not_ge hz
  have hd := mul_le_mul_of_nonneg_left (show ‖z‖ ≤ ‖z‖^2 by nlinarith)
    (show 0 ≤ Λ*veil a y by positivity)
  have hv := le_mul_of_one_le_right (show 0 ≤ Λ * (veil a y + veil a (y+z)) by positivity)
    (show 1 ≤ ‖z‖^2 by nlinarith)
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    (h.bound _) (h.bound _))) (h.linear _ _)).trans ?_)
  linarith only [hd,hv,show 0 ≤ Λ * veil a (y+z) * ‖z‖^2 by positivity]

theorem product_remainder (h : FactorBounds P a Λ) (hA : TestBound A L)
    (v y z : Velocity) :
    |P (y+z) * A (v+z) - P y * A v -
        (fderiv ℝ P y z * A v + P y * fderiv ℝ A v z)| ≤
      4*Λ*L * (veil a y + veil a (y+z)) * ‖z‖^2 := by
  have h₁ := h.remainder y z
  have h₂ := hA.increment (v+z) v
  rw [add_sub_cancel_left] at h₂
  have hl := h.pos
  have hu := hA.nonneg
  have hp := veil_pos a y
  have hq := veil_pos a (y+z)
  have hv : |A (v+z)| ≤ L := (Real.norm_eq_abs _).symm.trans_le (hA.value _)
  rw [show P (y+z) * A (v+z) - P y * A v -
        (fderiv ℝ P y z * A v + P y * fderiv ℝ A v z) =
      (P (y+z)-P y-fderiv ℝ P y z) * A (v+z) +
      fderiv ℝ P y z * (A (v+z) - A v) +
      P y * (A (v+z) - A v - fderiv ℝ A v z) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul h₁ hv (abs_nonneg _) (by positivity))
    (mul_le_mul (h.linear _ _) h₂ (abs_nonneg _) (by positivity)))
      (mul_le_mul (h.bound _) (hA.remainder _ _) (abs_nonneg _) (by positivity))).trans ?_
  linarith only [show 0 ≤ Λ*L*veil a (y+z)*‖z‖^2 by positivity]

end FactorBounds

end FengWangKac.Boltzmann
