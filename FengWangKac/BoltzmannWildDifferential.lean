import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Differentiation of a power series with uniformly bounded vector coefficients -/

noncomputable section
open Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a : ℕ → E} {C x r t L : ℝ}

def wildSeries (a : ℕ → E) (x : ℝ) := ∑' n, x^n • a n

theorem wildSeries_summable (ha : ∀ n, ‖a n‖ ≤ C) (hx : |x| < 1) :
    Summable (fun n => x^n • a n) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg _) hx).mul_right C)
    (fun n => by
      rw [norm_smul,Real.norm_eq_abs,abs_pow]
      exact mul_le_mul_of_nonneg_left (ha n) (by positivity))

theorem wildSeries_majorant (hr : 0 < r) (hr' : r < 1) (C : ℝ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*r^n*C) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le])
  simp only [pow_one] at h
  simpa only [add_mul,one_mul] using (h.add (summable_geometric_of_lt_one hr.le hr')).mul_right C

theorem wildSeries_derivative (ha : ∀ n, ‖a n‖ ≤ C) (hx : |x| < 1) :
    HasDerivAt (wildSeries a) (∑' n : ℕ, (((n:ℝ)+1)*x^n) • a (n+1)) x := by
  obtain ⟨r,hr,hr'⟩ := exists_between hx
  have hr0 := (abs_nonneg x).trans_lt hr
  let u := fun n : ℕ => ((n:ℝ)+1)*r^n*C
  let f := fun (n : ℕ) (y : ℝ) => y^(n+1) • a (n+1)
  let g := fun (n : ℕ) (y : ℝ) => (((n:ℝ)+1)*y^n) • a (n+1)
  have hf (n : ℕ) (y : ℝ) (_ : y ∈ Ioo (-r) r) : HasDerivAt (f n) (g n y) y := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,f,g] using
      (hasDerivAt_pow (n+1) y).smul_const (a (n+1))
  have hg (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-r) r) : ‖g n y‖ ≤ u n := by
    simp only [g,u,norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y)
      (abs_lt.mpr hy).le n) (by positivity)) (ha _) (norm_nonneg _) (by positivity)
  have hx' : x ∈ Ioo (-r) r := abs_lt.mp hr
  have hs := hasDerivAt_tsum_of_isPreconnected (wildSeries_majorant hr0 hr' C)
    isOpen_Ioo isPreconnected_Ioo hf hg hx'
    ((summable_nat_add_iff 1).mpr (wildSeries_summable ha hx)) hx'
  refine (hs.const_add (a 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
  have hi := wildSeries_summable ha ((abs_lt.mpr hy).trans hr')
  rw [wildSeries,hi.tsum_eq_zero_add,pow_zero,one_smul]

end FengWangKac.Boltzmann
