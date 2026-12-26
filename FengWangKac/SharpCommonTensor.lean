import FengWangKac.SharpCommonLaplace
import FengWangKac.SharpCommonProduct

/-!
# Uniform moments of the sum of the scores

The Laplace transform factors exactly under the initial product.
The quadratic one-label error is summable since the square of the
radius times the particle count is at most one.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff
namespace FengWangKac.Sharp.Common
open HigherBernstein

variable {n : ℕ} {l L G H r c : ℝ}

theorem tensor_tilt (hl : 0 < l) (hL : 0 < L) (d : Datum G H)
    (hf : GaussianProfile l L d.ref) (i : Fin 3) (hc : |c| ≤ d.h)
    (hn : (n:ℝ) * d.h^2 ≤ 1) :
    let X := fun v => partialD [i] (logDensity d.ref) v
    Integrable (fun V : Configuration n => exp (c * ∑ j, X (V j)) * tensorDensity d.ref V) ∧
    (∫ V : Configuration n, exp (c * ∑ j, X (V j)) * tensorDensity d.ref V) ≤
      exp (scoreCost l L G) := by
  intro X
  let g := fun v => exp (c * X v) * d.ref v
  have he : (fun V : Configuration n => exp (c * ∑ j, X (V j)) * tensorDensity d.ref V) =
      tensorDensity g := by
    funext V
    rw [mul_sum,exp_sum,tensorDensity,← prod_mul_distrib]
    rfl
  obtain ⟨hi,hb⟩ := tilt hl hL d hf i hc
  have hu : 0 ≤ ∫ v, g v := integral_nonneg fun v => mul_nonneg (exp_pos _).le (d.positive v).le
  rw [he,integral_tensorDensity]
  refine ⟨tensorDensity_integrable hi,(pow_le_pow_left₀ hu hb _).trans ?_⟩
  rw [← Real.exp_nat_mul,← mul_assoc]
  exact exp_le_exp.mpr (mul_le_of_le_one_left (scoreCost_nonneg hL _ _) hn)

theorem power_exp (r : ℝ) (hr : 0 < r) (x : ℝ) :
    |x|^r ≤ ((⌈r⌉₊.factorial:ℕ):ℝ) * (exp x + exp (-x)) := by
  let m := ⌈r⌉₊
  have hm : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have he : exp |x| ≤ exp x + exp (-x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos hx]; exact le_add_of_nonneg_left (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m.factorial))
  rcases le_total |x| 1 with hx|hx
  · exact (Real.rpow_le_one (abs_nonneg _) hx hr.le).trans
      (one_le_mul_of_one_le_of_one_le hm (one_le_exp (abs_nonneg _)))
  have hu := Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil r)
  rw [Real.rpow_natCast] at hu
  rw [mul_comm]
  exact hu.trans ((div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m))

theorem score_sum (hl : 0 < l) (hL : 0 < L) (d : Datum G H)
    (hf : GaussianProfile l L d.ref) (i : Fin 3)
    (hn : (n:ℝ) * d.h^2 ≤ 1) (hr : 0 < r) :
    let X := fun V : Configuration n => d.h * ∑ j, partialD [i] (logDensity d.ref) (V j)
    Integrable (fun V => |X V|^r * tensorDensity d.ref V) ∧
    (∫ V, |X V|^r * tensorDensity d.ref V) ≤
      (⌈r⌉₊.factorial:ℝ) * (exp (scoreCost l L G) + exp (scoreCost l L G)) := by
  intro X
  have hs : ContDiff ℝ ∞ (logDensity d.ref) := d.smooth.log fun v => (d.positive v).ne'
  have hc : Continuous X := continuous_const.mul (continuous_finset_sum _ fun j _ =>
    (HigherBernstein.smooth hs [i]).continuous.comp (continuous_apply j))
  have hu := (product_smooth (n := n) d.smooth).continuous
  obtain ⟨hp,hp'⟩ := tensor_tilt hl hL d hf i (c := d.h) (abs_of_pos d.small).le hn
  obtain ⟨hm,hm'⟩ := tensor_tilt hl hL d hf i (c := -d.h) (by rw [abs_neg,abs_of_pos d.small]) hn
  let A : ℝ := ⌈r⌉₊.factorial
  let Y := fun V => A * (exp (X V) * tensorDensity d.ref V + exp (-X V) * tensorDensity d.ref V)
  have hy : Integrable Y := by
    simp only [neg_mul] at hm
    exact (hp.add hm).const_mul A
  have hb (V : Configuration n) : |X V|^r * tensorDensity d.ref V ≤ Y V := by
    refine (mul_le_mul_of_nonneg_right (power_exp r hr (X V)) (tensorDensity_pos d.positive V).le).trans_eq ?_
    unfold Y A
    ring
  have hi : Integrable (fun V => |X V|^r * tensorDensity d.ref V) := by
    refine hy.mono' ((hc.abs.rpow_const fun _ => Or.inr hr.le).mul hu).aestronglyMeasurable
      (ae_of_all _ fun V => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tensorDensity_pos d.positive V).le)]
    exact hb V
  refine ⟨hi,(integral_mono hi hy hb).trans ?_⟩
  simp only [neg_mul] at hm hm'
  unfold Y X
  rw [integral_const_mul,integral_add hp hm]
  exact mul_le_mul_of_nonneg_left (add_le_add hp' hm') (Nat.cast_nonneg _)

end FengWangKac.Sharp.Common
