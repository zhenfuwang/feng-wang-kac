import FengWangKac.SharpTailDefect
import FengWangKac.MovingLog

/-!
# Pointwise estimate for the high-energy part of the power defect

A quadratic energy bound with a constant independent of N is enough
here because the second energy moment on the tail is exponentially small.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Sharp

variable {N : ℕ} {l L U H : ℝ} {f : Velocity → ℝ}

def tailErrorScale (l L U H : ℝ) :=
  4 * U * (3 * U + 5 * H) + meanDefectScale U H (L * exp (l / 3) / (l / 3)) (2 * (l / 3))

theorem tailErrorScale_nonneg (hb : FluxBounds f U H) (l L : ℝ) :
    0 ≤ tailErrorScale l L U H := by
  have hu := hb.gradient_nonneg
  have hh := hb.hessian_nonneg
  unfold tailErrorScale meanDefectScale
  positivity

theorem product_collision_energy (hn : 0 < N) (hb : FluxBounds f U H) (V : Configuration N) :
    collisionForm V (productScore f V) ≤ 4 * U * (3 * U + 5 * H) * energy V ^ 2 := by
  have hu := hb.gradient_nonneg
  have hh := hb.hessian_nonneg
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  unfold collisionForm
  refine (div_le_self (sum_nonneg fun _ _ => sum_nonneg fun _ _ => coulomb_nonneg _ _) hn').trans ?_
  rw [energy,sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun j => i < j) univ) (fun _ _ _ => by positivity))
  refine sum_le_sum fun j _ => ?_
  rw [real_inner_comm]
  exact (le_abs_self _).trans ((hb.pair_energy_le (V i) (V j)).trans
    (div_le_self (by positivity) ((bracket_ge_one _).trans
      (le_add_of_nonneg_right (bracket_pos _).le))))

theorem meanRate_energy (hf : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L)
    (hb : FluxBounds f U H) (V : Configuration N) :
    |meanRate f V| ≤ meanDefectScale U H (L * exp (l / 3) / (l / 3)) (2 * (l / 3)) * energy V := by
  rw [meanRate,energy,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    hb.meanDefect_bound (hf.fluxWeight hl hL) (V i))

theorem powerDefect_abs (hn : 0 < N) (hf : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) (hb : FluxBounds f U H)
    (A : Configuration N → Configuration N) (p : ℝ) (V : Configuration N) :
    |powerDefect A (productScore f) (meanRate f) p V| ≤
      collisionForm V (p • A V) / 4 + tailErrorScale l L U H * (1 + energy V) ^ 2 := by
  have he : 0 ≤ energy V := sum_nonneg fun _ _ => sq_nonneg _
  have hu := hb.gradient_nonneg
  have hh := hb.hessian_nonneg
  have h := KacEntropyYoung.absorb (by norm_num : (0:ℝ) < 2) V (productScore f V) (p • A V) 1 1
  norm_num [abs_mul] at h
  rw [powerDefect,abs_neg,tailErrorScale,add_mul,← add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have he' := (product_collision_energy hn hb V).trans
      (mul_le_mul_of_nonneg_left (show energy V ^ 2 ≤ (1 + energy V) ^ 2 by nlinarith)
        (by positivity))
    linarith only [h,he']
  · exact (meanRate_energy hf hl hL hb V).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (energy V)]) (abs_nonneg _))

end FengWangKac.Sharp
