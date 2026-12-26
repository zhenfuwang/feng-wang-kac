import FengWangKac.Kernel
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform smallness of flattened linear images

A nonzero operator on velocity space has a null kernel. Compactness of
the unit sphere in operator norm makes the resulting tube estimate
uniform. The envelope can be any nonnegative integrable function.
-/

noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology

namespace FengWangKac.WeightedCovariance

abbrev Operator := Velocity →L[ℝ] Velocity

theorem kernel_ne_ae {T : Operator} (hT : T ≠ 0) :
    ∀ᵐ v ∂volume, T v ≠ 0 := by
  have hk : LinearMap.ker T.toLinearMap ≠ ⊤ := by
    intro h
    apply hT
    ext v : 1
    exact LinearMap.mem_ker.mp (show v ∈ LinearMap.ker T.toLinearMap by rw [h]; exact Submodule.mem_top)
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule volume _ hk

def tube (g : Velocity → ℝ) (n : ℕ) (T : Operator) (v : Velocity) :=
  max (1 - n * ‖T v‖ ^ 2) 0 * g v

variable {g : Velocity → ℝ}

theorem tube_bound (hg : ∀ v, 0 ≤ g v) (n : ℕ) (T : Operator)
    (v : Velocity) : ‖tube g n T v‖ ≤ g v := by
  rw [tube, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (hg v))]
  exact mul_le_of_le_one_left (hg v) (max_le (sub_le_self _ (by positivity)) zero_le_one)

theorem tube_meas (hg : Integrable g) (n : ℕ) (T : Operator) :
    AEStronglyMeasurable (tube g n T) volume :=
  ((continuous_const.sub (continuous_const.mul (T.continuous.norm.pow 2))).max
    continuous_const).aestronglyMeasurable.mul hg.aestronglyMeasurable

theorem tube_small (hg : Integrable g) (hn : ∀ v, 0 ≤ g v) :
    ∃ n : ℕ, 0 < n ∧ ∀ T : Operator, ‖T‖ = 1 → (∫ v, tube g n T v) < 1 / 2 := by
  let U (n : ℕ) := {T : Operator | (∫ v, tube g n T v) < 1 / 2}
  have ho (n : ℕ) : IsOpen (U n) := by
    refine isOpen_lt (continuous_of_dominated (tube_meas hg n)
      (fun T => ae_of_all _ (tube_bound hn n T)) hg ?_) continuous_const
    filter_upwards with v
    have hc : Continuous (fun T : Operator => T v) := continuous_id.clm_apply continuous_const
    exact ((continuous_const.sub (continuous_const.mul (hc.norm.pow 2))).max
      continuous_const).mul continuous_const
  have hc : sphere (0 : Operator) 1 ⊆ ⋃ n, U n := by
    intro T hT
    rw [mem_sphere,dist_zero_right] at hT
    have ht : Tendsto (fun n => ∫ v, tube g n T v) atTop (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
      refine tendsto_integral_of_dominated_convergence g (fun n => tube_meas hg n T) hg
        (fun n => ae_of_all _ (tube_bound hn n T)) ?_
      filter_upwards [kernel_ne_ae (norm_ne_zero_iff.mp (hT.trans_ne one_ne_zero))] with v hv
      have hp : 0 < ‖T v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) _
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually
        (eventually_ge_atTop 1)] with n h
      simp [tube,max_eq_right (sub_nonpos.mpr h)]
    rw [integral_zero] at ht
    obtain ⟨n,h⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
    exact mem_iUnion.mpr ⟨n,h⟩
  have hm : Monotone U := by
    intro n m h T hT
    have hi (k : ℕ) := hg.mono' (tube_meas hg k T) (ae_of_all _ (tube_bound hn k T))
    refine lt_of_le_of_lt (integral_mono (hi m) (hi n) ?_) hT
    intro v
    exact mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sq_nonneg _)) _) le_rfl) (hn v)
  obtain ⟨n,hs⟩ := (isCompact_sphere _ _).elim_directed_cover U ho hc hm.directed_le
  exact ⟨n+1,Nat.succ_pos _,fun T hT => hm (Nat.le_succ n)
    (hs (by rw [mem_sphere,dist_zero_right]; exact hT))⟩

end FengWangKac.WeightedCovariance
