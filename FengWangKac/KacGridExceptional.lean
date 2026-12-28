import FengWangKac.KacGridRefine
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Exceptional sets of summable geometric size -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

theorem eventually_clear [IsFiniteMeasure Q] (D : ℕ → Set Ω) (hA : 0 ≤ A)
    (h : ∀ n, Q.real (D n) ≤ A * (64/81 : ℝ)^n) :
    ∀ᵐ x ∂Q, ∀ᶠ n in atTop, x ∉ D n := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 64/81)
    (by norm_num)).mul_left A
  apply ae_eventually_notMem
  have he := ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg hA (by positivity : 0 ≤ (64/81 : ℝ)^n)) hs
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_)
    (he.symm.trans_lt ENNReal.ofReal_lt_top))
  intro n
  rw [← ofReal_measureReal (μ := Q) (s := D n)]
  exact ENNReal.ofReal_le_ofReal (h n)

def bad (Y : ℝ → Ω → ℝ) (n : ℕ) (s t : ℝ) : Set Ω :=
  {x | tolerance n ^ 4 ≤ (Y t x - Y s x)^4}

omit [MeasurableSpace Ω] in
theorem good_distance {x : Ω} (h : x ∉ bad Y n s t) :
    dist (Y t x) (Y s x) ≤ tolerance n := by
  rw [Real.dist_eq]
  by_contra! he
  apply h
  change tolerance n ^ 4 ≤ (Y t x - Y s x)^4
  have hb := pow_le_pow_left₀ (tolerance_pos n).le he.le 4
  simpa [Even.pow_abs (by decide : Even 4)] using hb

end FengWangKac.KacProcess.Grid
