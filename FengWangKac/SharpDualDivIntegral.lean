import FengWangKac.SharpDualGroupCost
import FengWangKac.SharpDualWeighted

/-! # Integrable divergence majorants under the particle law -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.DualFlux.Split
open Rosenthal

variable {N n m : ℕ} {e : Split N n m} {G H p B M : ℝ} {f : Velocity → ℝ}
  {P R : Configuration N → ℝ} {q : Configuration n → AffineMode} {hf : PositiveDensity f}

def divMajor (e : Split N n m) (f : Velocity → ℝ) (q : Configuration n → AffineMode)
    (V : Configuration N) := divWeight f (active e V) * ‖q (passive e V)‖

theorem GroupBound.div_major (h : GroupBound e (hf.law : Measure Velocity) R (2-p) f q B)
    (hr : Likelihood hf P R) (hx : FluxBounds f G H)
    (hi : Integrable (powerDensity P (tensorDensity f) p))
    (hb : (∫ V, powerDensity P (tensorDensity f) p V) ≤ M) :
    Integrable (fun V => divMajor e f q V * P V) ∧
    (∫ V, divMajor e f q V * P V)^2 ≤ M * B := by
  have hm : Measurable (divMajor e f q) :=
    ((divWeight_measurable hx).comp (active_smooth e).continuous.measurable).mul
      (h.meas.comp (passive_smooth e).continuous.measurable).norm
  apply hr.weighted hi hb hm
  · simp_rw [divMajor,mul_pow]
    exact h.div_int
  · simp_rw [divMajor,mul_pow]
    exact h.div_bound

theorem divMajor_bound {ε : ℝ} (hε : 0 ≤ ε) (V : Configuration N) (he : 0 < ell (active e V))
    {w : Configuration n → ℝ} (hw : ∀ X, |w X| ≤ ‖q X‖)
    {z : AffineMode} (hz : ‖z‖ = 1) (f : Velocity → ℝ) :
    |w (passive e V) * groupDivergence f ε (active e V) z| ≤ divMajor e f q V := by
  have hb := divWeight_bound f _ hε he z
  rw [hz,mul_one] at hb
  rw [abs_mul,mul_comm]
  exact mul_le_mul hb (hw _) (abs_nonneg _) ((abs_nonneg _).trans hb)

end FengWangKac.Sharp.DualFlux.Split
