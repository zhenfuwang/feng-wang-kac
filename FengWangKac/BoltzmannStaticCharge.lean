import FengWangKac.BoltzmannStaticMarginal

/-! # The logarithm of the tilt along a collision -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

def charge (K : ℝ) (H : Set Velocity) (V Y : Configuration n) :=
  weight K H V * log (boost H Y / boost H V)

theorem charge_zero (H : Set Velocity) (V : Configuration n) :
    charge K H V V = 0 := by
  have hp := zero_lt_one.trans_le (boost_bounds H V).1
  rw [charge,div_self hp.ne',Real.log_one,mul_zero]

theorem charge_nonneg (K : ℝ) (hv : V ∉ two H n) (Y : Configuration n) :
    0 ≤ charge K H V Y := by
  rw [charge,boost_out hv,div_one]
  exact mul_nonneg (weight_bounds K H V).1 (Real.log_nonneg (boost_bounds H Y).1)

theorem charge_floor (K : ℝ) (H : Set Velocity) (V Y : Configuration n) :
    -(2 * log 2) ≤ charge K H V Y := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  by_cases hv : V ∈ lowEnergy K n
  · rw [charge,weight,indicator_of_mem hv,
      Real.log_div (zero_lt_one.trans_le (boost_bounds H Y).1).ne'
        (zero_lt_one.trans_le (boost_bounds H V).1).ne']
    have hn := Real.log_nonneg (boost_bounds H Y).1
    by_cases h : V ∈ two H n
    · rw [boost_mem h]; linarith
    rw [boost_out h,Real.log_one]; linarith
  rw [charge,weight,indicator_of_notMem hv,zero_mul]
  linarith

theorem charge_gain (hv : V ∈ inputs K H P Q i j)
    {Y : Configuration n} (hy : Y ∈ two H n) : charge K H V Y = log 2 := by
  obtain ⟨_,_,hs,hh⟩ := inputs_mem hv
  have hx : V ∉ two H n := fun h => hh (two_subset H n h)
  rw [charge,weight,indicator_of_mem hs,boost_out hx,boost_mem hy,div_one,one_mul]

theorem charge_meas (hh : MeasurableSet H) (K : ℝ) (V : Configuration n) (i j : Fin n) :
    Measurable (fun σ => charge K H V (collide i j V σ)) := by
  have hm : Measurable (boost H : Configuration n → ℝ) :=
    measurable_const.add (measurable_const.indicator (two_meas hh n))
  exact measurable_const.mul (((hm.comp ((continuous_collide i j).measurable.comp
    measurable_prodMk_left)).div measurable_const).log)

theorem scaled_flux (h : TiltLaw K H f n) (hf : PositiveDensity f) (W : Rate)
    (hij : i ≠ j) (V : Configuration n) (σ : Direction) :
    mass K H f n * (W.particle hij).logFlux (density K H f) (tensorDensity f) (V,σ) =
      charge K H V (collide i j V σ) * tensorDensity f V := by
  rw [Jump.logFlux,Rate.particle_target,nextState]
  simp only [density_ratio hf]
  by_cases hv : V ∈ lowEnergy K n
  · have hy := ((lowEnergy_sector K n).invariant V i j σ).mpr hv
    simp only [density,charge,weight,indicator_of_mem hv,indicator_of_mem hy]
    rw [mul_div_mul_left _ _ (inv_ne_zero h.pos.ne')]
    field_simp [h.pos.ne']
  rw [density_out hv H f,zero_mul,mul_zero,charge,weight,indicator_of_notMem hv,zero_mul,zero_mul]

end Packets.Static

end FengWangKac.Boltzmann
