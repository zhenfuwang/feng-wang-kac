import FengWangKac.SharpCommonCalculus
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exponential bounds closed under the ordered product rule -/

noncomputable section
open Real
namespace FengWangKac.Sharp.Common

variable {α : Type} {h b u v : α → ℝ} {j k : ℕ}

def Growth (h b : α → ℝ) (j : ℕ) (u : α → ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ x, h x ^ j * |u x| ≤ exp (A * b x)

theorem growth_of_le (hb : ∀ x, 1 ≤ b x) (C D : ℝ)
    (hu : ∀ x, h x ^ j * |u x| ≤ C * exp (D * b x)) :
    Growth h b j u := by
  refine ⟨1+|C|+|D|,by positivity,fun x => (hu x).trans ?_⟩
  rw [add_mul,exp_add]
  have hx := hb x
  have hx' := zero_le_one.trans hx
  refine (mul_le_mul ?_ ?_ (exp_pos _).le (exp_pos _).le)
  · refine (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans ?_)
    exact (le_mul_of_one_le_right (by positivity) hx).trans
      (by linarith only [add_one_le_exp ((1+|C|)*b x)])
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self D) hx')

theorem Growth.add (hu : Growth h b j u) (hv : Growth h b j v)
    (hh : ∀ x, 0 < h x) (hb : ∀ x, 1 ≤ b x) :
    Growth h b j (fun x => u x + v x) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb'⟩ := hv
  refine growth_of_le hb 2 (A+B) fun x => ?_
  have hx := zero_le_one.trans (hb x)
  rw [two_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg (hh x).le _)).trans ?_
  rw [mul_add]
  exact add_le_add ((ha x).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hx)))
    ((hb' x).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hx)))

theorem growth_calculus (hh : ∀ x, 0 < h x) (hh' : ∀ x, h x ≤ 1) (hb : ∀ x, 1 ≤ b x) :
    Calculus (Growth h b) := by
  constructor
  · exact fun _ => ⟨1,zero_lt_one,fun x => by simpa using (exp_pos (b x)).le⟩
  · exact fun hu hv => hu.add hv hh hb
  · intro j u v hu hv
    have he : Growth h b j (fun x => -v x) := by
      simpa only [Growth,abs_neg] using hv
    simpa only [sub_eq_add_neg] using hu.add he hh hb
  · intro j k u v hu hv
    obtain ⟨A,hA,ha⟩ := hu
    obtain ⟨B,hB,hb'⟩ := hv
    refine ⟨_,add_pos hA hB,fun x => ?_⟩
    rw [add_mul,exp_add,pow_add,abs_mul,mul_mul_mul_comm]
    exact mul_le_mul (ha x) (hb' x) (mul_nonneg (pow_nonneg (hh x).le _) (abs_nonneg _))
      (exp_pos _).le
  · intro j k u hj hu
    obtain ⟨A,hA,ha⟩ := hu
    exact ⟨A,hA,fun x => (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (hh x).le (hh' x) hj) (abs_nonneg _)).trans (ha x)⟩

end FengWangKac.Sharp.Common
