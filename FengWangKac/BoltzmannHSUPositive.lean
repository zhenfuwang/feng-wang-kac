import FengWangKac.BoltzmannHSUUpper

/-! # One-sided comparison for integral primitives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

def active (x : ℝ) := if 0 < x then (1:ℝ) else 0
def excess (x : ℝ) := max x 0

theorem active_meas : Measurable active :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem active_bounds (x : ℝ) : active x ∈ Icc (0:ℝ) 1 := by unfold active; split <;> simp

theorem excess_pos (x : ℝ) : 0 ≤ excess x := le_max_right _ _
theorem excess_eq (x : ℝ) : excess x = active x * x := by
  unfold active excess
  split_ifs with h
  · rw [max_eq_left h.le,one_mul]
  rw [max_eq_right (not_lt.mp h),zero_mul]

def ramp (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (((n:ℝ)+1)*x))
def floorCost (n : ℕ) (x : ℝ) : ℝ := ramp n x * x - (1/((n:ℝ)+1)) * (ramp n x)^2 / 2

theorem ramp_bounds (n : ℕ) (x : ℝ) : ramp n x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_cont (n : ℕ) : Continuous (ramp n) := by unfold ramp; fun_prop

theorem ramp_limit (x : ℝ) : Tendsto (fun n => ramp n x) atTop (𝓝 (active x)) := by
  unfold active
  split_ifs with h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/x))]
      with n hn
    exact (min_eq_left (le_max_of_le_right (show (1:ℝ) ≤ (n+1)*x by
      linarith only [(div_le_iff₀ h).mp hn,h]))).symm
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have hp : (n+1:ℝ)*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
  change 0 = ramp n x
  rw [ramp,max_eq_left hp,min_eq_right zero_le_one]

theorem floor_limit (x : ℝ) : Tendsto (fun n => floorCost n x) atTop (𝓝 (excess x)) := by
  simpa only [zero_mul,zero_div,sub_zero,← excess_eq] using ((ramp_limit x).mul_const x).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat.mul ((ramp_limit x).pow 2)).div_const 2)

theorem floor_support (n : ℕ) (x y : ℝ) :
    ramp n x * (y - x) ≤ floorCost n y - floorCost n x := by
  have hr : (ramp n x - ramp n y) * (((n:ℝ)+1)*y - ramp n y) ≤ 0 := by
    have hh := ramp_bounds n x
    unfold ramp
    rcases le_total (((n:ℝ)+1)*y) 0 with h|h
    · rw [max_eq_left h,min_eq_right zero_le_one,sub_zero,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hh.1 h
    rw [max_eq_right h]
    rcases le_total (1:ℝ) (((n:ℝ)+1)*y) with h'|h'
    · rw [min_eq_left h']
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.2) (sub_nonneg.mpr h')
    rw [min_eq_right h',sub_self,mul_zero]
  unfold floorCost
  field_simp
  linarith only [hr,sq_nonneg (ramp n x - ramp n y)]

theorem positive_chain {z J : ℝ → ℝ} (hT : 0 ≤ T) (hi : IntervalIntegrable J volume 0 T)
    (he : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ r in (0:ℝ)..t, J r) :
    excess (z T) - excess (z 0) = ∫ r in (0:ℝ)..T, active (z r) * J r := by
  have hc : ContinuousOn z (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le hT] at h
    exact (continuousOn_const (c := z 0) |>.add h).congr he
  have hx (n : ℕ) : floorCost n (z T) - floorCost n (z 0) =
      ∫ r in (0:ℝ)..T, ramp n (z r) * J r :=
    Primitive.convex_chain (z := z) (w := fun r => ramp n (z r))
      (F := fun r => floorCost n (z r)) hT hi he
      ((ramp_cont n).comp_continuousOn hc) (fun _ _ _ _ => floor_support _ _ _)
  refine tendsto_nhds_unique ((floor_limit (z T)).sub (floor_limit (z 0))) ?_
  simp_rw [hx,intervalIntegral.integral_of_le hT]
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi
  refine tendsto_integral_of_dominated_convergence (fun r => ‖J r‖) (fun n => ?_) hj.norm
    (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => (ramp_limit (z r)).mul_const _)
  · exact (((ramp_cont n).comp_continuousOn hc).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc |>.mul hj.aestronglyMeasurable
  rw [norm_mul,Real.norm_of_nonneg (ramp_bounds _ _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (ramp_bounds _ _).2

end FengWangKac.Boltzmann.HSU
