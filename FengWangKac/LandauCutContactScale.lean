import FengWangKac.LandauCutBarrier

/-! # A scale invariant integral bound at a polynomial contact -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem bracket_four (y : Velocity) :
    bracket y ^ 4 ≤ 4 * max 1 ‖y‖ ^ 4 := by
  have h : bracket y ^ 2 ≤ 2 * max 1 ‖y‖ ^ 2 := by
    rw [bracket_sq]
    have hi := pow_le_pow_left₀ zero_le_one (le_max_left 1 ‖y‖) 2
    have hj := pow_le_pow_left₀ (norm_nonneg y) (le_max_right 1 ‖y‖) 2
    linarith
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2]

theorem scaled_at_contact (hf : Data R B f) (hn : 2 ≤ n)
    (hh : ∀ w, f w ≤ M*weight n w) (hx : f x = M*weight n x) :
    Bounded (fun y => f (bracket x • y)) (4*B) := by
  have hx' := bracket_pos x
  have hb := (hf.nonneg x).trans (hf.range x).2
  have hm : M = f x * bracket x ^ (2*n) := by
    rw [hx,weight,inv_mul_cancel_right₀ (by positivity)]
  intro y
  have hu := hf.nonneg (bracket x • y)
  have hy := bracket_pos (bracket x • y)
  have h : f (bracket x • y) * max 1 ‖y‖ ^ 4 ≤ B := by
    rcases le_total ‖y‖ 1 with h|h
    · simpa [max_eq_left h] using (hf.range (bracket x • y)).2
    rw [max_eq_right h]
    have hh' := hh (bracket x • y)
    rw [weight,← div_eq_mul_inv,le_div_iff₀ (by positivity),hm] at hh'
    have hk := norm_le_bracket (bracket x • y)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hx'] at hk
    apply le_of_mul_le_mul_right _ (pow_pos hx' (2*n))
    calc
      _ ≤ f (bracket x • y) * ‖y‖^(2*n) * bracket x^(2*n) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h (by omega)) hu) (by positivity)
      _ = f (bracket x • y) * (bracket x*‖y‖)^(2*n) := by rw [mul_pow];ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk _) hu).trans
        (hh'.trans (mul_le_mul_of_nonneg_right (hf.range x).2 (by positivity)))
  have hby := bracket_pos y
  rw [abs_of_nonneg hu,weight,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  change f (bracket x • y) * bracket y^4 ≤ 4*B
  nlinarith only [mul_le_mul_of_nonneg_left (bracket_four y) hu,h]

end Cut

end Landau

end FengWangKac
