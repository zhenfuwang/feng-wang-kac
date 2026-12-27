import FengWangKac.BoltzmannJumpEntropy

/-! # The gain from pairing the two directions of an entropy flux -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F G P : α → ℝ} {J : Jump μ}
variable {x y a b d : ℝ}

theorem log_flux_ordered (hx : 0 < x) (hy : 0 < y) (h : y ≤ x) (d : ℝ) :
    (x-y)*(log (y/x)-d) ≤ (x+y)*d^2 := by
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at hl
  have hh := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
  apply le_of_mul_le_mul_left _ hx
  linarith only [hh,sq_nonneg (x-y+x*d/2),sq_nonneg (x*d),mul_nonneg
    (mul_pos hx hy).le (sq_nonneg d)]

theorem log_flux_square (hx : 0 < x) (hy : 0 < y) (d : ℝ) :
    (x-y)*(log (y/x)-d) ≤ (x+y)*d^2 := by
  rcases le_total y x with h|h
  · exact log_flux_ordered hx hy h d
  have hh := log_flux_ordered hy hx h (-d)
  rw [neg_sq,add_comm y x,log_div hx.ne' hy.ne'] at hh
  rw [log_div hy.ne' hx.ne']
  exact le_trans (le_of_eq (by ring)) hh

namespace Jump

def squareFlux (J : Jump μ) (F G : α → ℝ) (z : α × Direction) :=
  F z.1 * log (G (J.target z) / G z.1) ^ 2

theorem paired_flux (J : Jump μ) (F : α → ℝ) (hg : ∀ a, 0 < G a)
    (z : α × Direction) (hx : 0 ≤ F z.1) (hy : 0 ≤ F (J.target z))
    (hs : 0 < F z.1 ↔ 0 < F (J.target z)) :
    J.logFlux F G z + J.logFlux F G (J.flip z) ≤
      J.squareFlux F G z + J.squareFlux F G (J.flip z) := by
  simp only [logFlux,squareFlux,likelihood,J.target_flip]
  change F z.1 * log (F (J.target z) / G (J.target z) / (F z.1 / G z.1)) +
    F (J.target z) * log (F z.1 / G z.1 / (F (J.target z) / G (J.target z))) ≤
    F z.1 * log (G (J.target z) / G z.1) ^ 2 + F (J.target z) * log (G z.1 / G (J.target z)) ^ 2
  rcases hx.eq_or_lt with he|hp
  · have hy' : F (J.target z) = 0 := le_antisymm (not_lt.mp (mt hs.mpr
      (not_lt.mpr he.ge))) hy
    simp [← he,hy']
  have hq := hs.mp hp
  have hx' := hg z.1
  have hy' := hg (J.target z)
  have hh := log_flux_square hp hq (log (G (J.target z) / G z.1))
  rw [log_div hq.ne' hp.ne',log_div hy'.ne' hx'.ne'] at hh
  rw [log_div (by positivity) (by positivity),log_div (div_pos hp hx').ne'
    (div_pos hq hy').ne',log_div hq.ne' hy'.ne',log_div hp.ne' hx'.ne',
    log_div hy'.ne' hx'.ne',log_div hx'.ne' hy'.ne']
  linarith only [hh]

end Jump

end FengWangKac.Boltzmann
