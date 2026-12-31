import FengWangKac.BoltzmannSampleRemainder

/-! # A finite-sample estimate depending only on the square tail of one pair -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Sample
open Sums Sharp Sharp.Rosenthal Sharp.Ghost

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]


def cost (n : ℕ) (A : ℝ) :=
  (√(n:ℝ) * n) * (slope⁻¹ * exp (-slope * (8*√(n:ℝ))) * (2 * exp (1/2)) +
      exp (-5*√(n:ℝ))) + n^2*A

theorem cost_nonneg (n : ℕ) (hA : 0 ≤ A) : 0 ≤ cost n A := by
  have := slope_pos
  unfold cost
  positivity

theorem cost_mono (n : ℕ) (h : A ≤ B) : cost n A ≤ cost n B :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg _))

omit [IsProbabilityMeasure μ] in
theorem overflow_meas (hc : Centered μ H) :
    Measurable (overflow (n := n) H) := by
  have hm := hc.measurable
  unfold overflow squares Sums.pairSum
  simp_rw [← sum_edges]
  fun_prop

theorem overflow_bound (hc : Centered μ H) (hn : 2 ≤ n)
    (hh : Expected (μ.prod μ) (fun z => H z ^ 2) 1) :
    Expected (law μ n) (overflow H) (cost n (pairTail μ n H)) := by
  have hp := projected_tail ((clipped_test hc n).int μ).meas (drift_range hc n)
    (show 0 < n by omega) (drift_mean hc n hh)
  have hd := (noise_tail hc hn).add hp
  exact ((hd.scale (by positivity : 0 ≤ √(n:ℝ) * n)).add (remainder_mean hh n)).mono
    (overflow_meas hc) (fun _ => le_max_right _ _) (overflow_le hc hn)

/-- A canonical kernel with unit second moment has a Gaussian-chaos tail
up to an explicit error controlled by the square tail of one pair. -/
theorem bound (hc : Centered μ H) (hn : 2 ≤ n)
    (hh : Expected (μ.prod μ) (fun z => H z ^ 2) 1)
    (ht : pairTail μ n H ≤ A) (hs : 0 ≤ s) :
    Expected (law μ n) (fun V => max (|stat n H V| - 512*s) 0)
      (signCost s + 16 * cost n A) := by
  have hi : MemLp H 2 (μ.prod μ) :=
    (memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).mpr hh.integrable
  exact statistic_tail hc (hi.integrable (by norm_num)) hn hs
    ((overflow_bound hc hn hh).trans (cost_mono n ht))

end Continuation.Fluctuation.Restart.Sample
end FengWangKac.Boltzmann
