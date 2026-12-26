import FengWangKac.SharpFirstEntropy
import FengWangKac.SharpFirstWeak

/-! # The initial trace in the shifted entropy -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.First

variable {n : ℕ} {P : Configuration n → ℝ} {f g : Velocity → ℝ}

theorem initial (hn : 1 ≤ n) (hf : PositiveDensity f)
    (h : P =ᵐ[volume] tensorDensity f) (hg : g =ᵐ[volume] oneVelocity hn P) :
    g =ᵐ[volume] f := by
  filter_upwards [hg,Common.fiber_ae hn h] with v hv hw
  rw [hv]
  change (∫ Y, P (Common.assemble hn v Y)) = _
  rw [integral_congr_ae (show (fun Y => P (Common.assemble hn v Y)) =ᵐ[volume]
    (fun Y => tensorDensity f (Common.assemble hn v Y)) from hw)]
  unfold Common.assemble
  simp only [tensorDensity_joinBlocks,integral_const_mul,tensorDensity_mass_one hf.mass,mul_one]
  simp [tensorDensity]

theorem value_self {y : ℝ} (hy : 0 < y) : value y y = 0 := by
  rw [value_eq hy,slope,← two_mul,div_self (by positivity),log_one]
  ring

theorem initial_entropy (hn : 1 ≤ n) (hf : PositiveDensity f)
    (h : P =ᵐ[volume] tensorDensity f) (hg : g =ᵐ[volume] oneVelocity hn P) :
    entropy g f = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [initial hn hf h hg] with v hv
  rw [hv,value_self (hf.pos v),Pi.zero_apply]

end FengWangKac.Sharp.First
