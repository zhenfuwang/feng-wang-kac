import Mathlib.Topology.Semicontinuous
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# The lower semicontinuous extension of the logarithmic cost

The variational formula also treats a vanishing pre-collision density.
A positive density jumping into a zero has infinite cost.
-/

noncomputable section
open Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {x y : ℝ}

def ell (x y : ℝ) := x * log (x/y) - x + y

def extendedEll (x y : ℝ) : ℝ≥0∞ := ⨆ t : ℝ, ENNReal.ofReal (x*t - y*(exp t - 1))

theorem ell_lsc : LowerSemicontinuous (fun p : ℝ × ℝ => extendedEll p.1 p.2) :=
  lowerSemicontinuous_iSup fun _ => (ENNReal.continuous_ofReal.comp
    ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const))).lowerSemicontinuous

theorem ell_young (hx : 0 ≤ x) (hy : 0 < y) (t : ℝ) :
    x*t - y*(exp t - 1) ≤ ell x y := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp only [ell,zero_mul,sub_self,zero_add]
    linarith only [mul_pos hy (exp_pos t)]
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos (mul_pos hy (exp_pos t)) h)) h.le
  rw [log_div (mul_pos hy (exp_pos t)).ne' h.ne',log_mul hy.ne' (exp_pos t).ne',
    log_exp,mul_sub x (_ / x),mul_div_cancel₀ _ h.ne'] at hl
  rw [ell,log_div h.ne' hy.ne']
  linarith only [hl]

theorem ell_nonneg (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ ell x y := by
  simpa only [exp_zero,sub_self,mul_zero] using ell_young hx hy 0

theorem extendedEll_pos (hx : 0 < x) (hy : 0 < y) : extendedEll x y = ENNReal.ofReal (ell x y) := by
  apply le_antisymm (iSup_le fun t => ENNReal.ofReal_le_ofReal (ell_young hx.le hy t))
  refine le_iSup_of_le (log (x/y)) ?_
  rw [exp_log (div_pos hx hy),mul_sub y,mul_div_cancel₀ _ hy.ne',mul_one,ell]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

@[simp] theorem extendedEll_zero_left (hy : 0 ≤ y) : extendedEll 0 y = ENNReal.ofReal y := by
  apply le_antisymm
  · refine iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
    linarith only [mul_nonneg hy (exp_pos t).le]
  have he : Tendsto (fun t => 0*t - y*(exp t - 1)) atBot (𝓝 y) := by
    simpa using ((tendsto_const_nhds (x := (0:ℝ))).sub
      ((tendsto_exp_atBot.sub_const 1).const_mul y))
  exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp he)
    fun t => le_iSup (fun u : ℝ => ENNReal.ofReal (0*u - y*(exp u-1))) t

@[simp] theorem extendedEll_zero_right (hx : 0 < x) : extendedEll x 0 = ∞ := by
  apply top_unique
  have he : Tendsto (fun t : ℝ => x*t - 0*(exp t - 1)) atTop atTop := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hx
  exact le_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp he)
    fun t => le_iSup (fun u : ℝ => ENNReal.ofReal (x*u - 0*(exp u-1))) t

theorem ell_finite (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x → 0 < y) :
    0 ≤ ell x y ∧ extendedEll x y = ENNReal.ofReal (ell x y) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa only [ell,zero_mul,sub_self,zero_add,extendedEll_zero_left hy,and_true] using hy
  exact ⟨ell_nonneg h.le (hs h),extendedEll_pos h (hs h)⟩

theorem ell_identity (x y : ℝ) : x * log (y/x) + ell x y = y - x := by
  rw [ell,← inv_div,log_inv]
  ring

end FengWangKac.Boltzmann
