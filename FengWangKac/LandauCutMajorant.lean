import FengWangKac.LandauCutOrderBound

/-! # A weighted integrable majorant covering both singularities in three dimensions -/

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

theorem kernel_shift (hg : Singular n K g) (hn : n ≤ 2)
    {x w : Velocity} (he : x ≠ w) :
    bracket x^n * |g (x-w)| ≤ 4 * bracket w^2 * K / min 1 (‖x-w‖^2) := by
  have hd := norm_sub_pos_iff.mpr he
  have hw := bracket_ge_one w
  have hw' := bracket_pos w
  have ha : (2*bracket w)^n ≤ 4*bracket w^2 :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ 2*bracket w) hn).trans_eq (by ring)
  rcases le_total ‖x-w‖ 1 with hz|hz
  · rw [min_eq_right (pow_le_one₀ hd.le hz),le_div_iff₀ (by positivity)]
    have hx : bracket x ≤ 2*bracket w := by linarith [bracket_le_dist_add x w]
    have hy : ‖x-w‖^2 ≤ ‖x-w‖^n := pow_le_pow_of_le_one hd.le hz hn
    calc
      _ = bracket x^n * (‖x-w‖^2 * |g (x-w)|) := by ring
      _ ≤ _ := mul_le_mul ((pow_le_pow_left₀ (bracket_pos x).le hx n).trans ha)
        ((mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans (hg _)) (by positivity) (by positivity)
  rw [min_eq_left (one_le_pow₀ hz),div_one]
  have hx : bracket x ≤ 2*bracket w*‖x-w‖ := by
    linarith [bracket_le_dist_add x w,le_mul_of_one_le_right hw'.le hz,
      le_mul_of_one_le_left hd.le hw]
  calc
    _ ≤ (2*bracket w*‖x-w‖)^n * |g (x-w)| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos _).le hx _) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul ha (hg _) (by positivity) (by positivity)

theorem envelope_min (x w : Velocity) (he : x ≠ w) :
    weight 2 w / min 1 (‖x-w‖^2) ≤ envelope x w := by
  rcases le_total 1 (‖x-w‖^2) with hh|hh
  · rw [min_eq_left hh,div_one]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _)
  rw [min_eq_right hh]
  exact (inv_bounds x w he).2

end Cut

end Landau

end FengWangKac
