import FengWangKac.SharpPairBand
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing ordinary entropy bands
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

open Filter Finset
open scoped Topology

theorem decay_nonneg (θ : ℝ) (j : ℕ) : 0 ≤ decay θ j := by
  unfold decay
  positivity

theorem decay_summable (hθ : 0 < θ) : Summable (decay θ) := by
  have h₁ : 1 < (2:ℝ)^θ := Real.one_lt_rpow (by norm_num) hθ
  have h₂ : ((2:ℝ)^θ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h₁
  have h₃ : ‖((2:ℝ)^θ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact h₂
  change Summable (fun j => decay θ j)
  simpa only [decay,add_mul,one_mul,pow_one] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 h₃).add
      (summable_geometric_of_lt_one (by positivity) h₂)

omit [MeasurableSpace α] in
theorem strip_mono (a : α → ℝ) (b : α × α → ℝ) : Monotone (strip a b) := by
  intro i j hij z hz
  exact ⟨hz.1,le_trans (show b z ≤ (2:ℝ)^(i+4) from hz.2)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hij 4))⟩

omit [MeasurableSpace α] in
theorem strip_union (a : α → ℝ) (b : α × α → ℝ) : (⋃ j, strip a b j) = box a := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j,hj⟩
    exact hj.1
  · intro hz
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (b z) (by norm_num : (1:ℝ) < 2)
    exact ⟨j,hz,hj.le.trans (pow_le_pow_right₀ (by norm_num) (by omega : j ≤ j+4))⟩

namespace Data

theorem finite_strips (d : Data μ a b m A θ) (n : ℕ) :
    m^2 * (∫ z in strip a b n, info a b z ∂μ.prod μ) ≤
      1024000000*A^4 + (480000000*A^4) * ∑ j ∈ range n, decay θ j := by
  induction n with
  | zero => simpa using d.first_strip
  | succ n ih =>
    have hh := d.next_strip n
    rw [integral_diff (d.meas_strip n) d.int_info.integrableOn (strip_mono a b n.le_succ)] at hh
    rw [sum_range_succ]
    linarith only [ih,hh]

theorem box_entropy (d : Data μ a b m A θ) :
    m^2 * (∫ z in box a, info a b z ∂μ.prod μ) ≤
      1024000000*A^4 + (480000000*A^4) * ∑' j, decay θ j := by
  have hh := tendsto_setIntegral_of_monotone d.meas_strip (strip_mono a b) d.int_info.integrableOn
  rw [strip_union] at hh
  exact le_of_tendsto_of_tendsto (hh.const_mul (m^2)) (tendsto_const_nhds.add
    ((decay_summable d.exponent.1).hasSum.tendsto_sum_nat.const_mul (480000000*A^4)))
    (Eventually.of_forall d.finite_strips)

end Data
end FengWangKac.Sharp.Pair
