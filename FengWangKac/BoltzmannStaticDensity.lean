import FengWangKac.BoltzmannStaticTilt

/-! # Normalization and likelihood of the two-hit particle density -/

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

def mass (K : ℝ) (H : Set Velocity) (f : Velocity → ℝ) (n : ℕ) :=
  ∫ V : Configuration n, weight K H V * tensorDensity f V

def density (K : ℝ) (H : Set Velocity) (f : Velocity → ℝ) (V : Configuration n) :=
  (mass K H f n)⁻¹ * (weight K H V * tensorDensity f V)

theorem weight_int (hh : MeasurableSet H) (hf : PositiveDensity f) (K : ℝ) (n : ℕ) :
    Integrable (fun V : Configuration n => weight K H V * tensorDensity f V) :=
  (tensorDensity_integrable hf.integrable).bdd_mul (weight_meas hh K n).aestronglyMeasurable
    ⟨2,fun V => (Real.norm_of_nonneg (weight_bounds K H V).1).trans_le (weight_bounds K H V).2⟩

theorem mass_bounds (hh : MeasurableSet H) (hf : PositiveDensity f)
    (hg : GaussianDatum f C a) (hn : 2 ≤ n) :
    mass (tailLevel C a) H f n ∈ Icc (1/2:ℝ) 2 := by
  let K := tailLevel C a
  have hi := weight_int hh hf K n
  have hj := tensorDensity_integrable (N := n) hf.integrable
  constructor
  · refine (hg.retained_half hn).trans (integral_mono
      (hj.indicator (lowEnergy_sector _ n).measurable) hi ?_)
    intro V
    by_cases hv : V ∈ lowEnergy K n
    · change (lowEnergy K n).indicator (tensorDensity f) V ≤ weight K H V * tensorDensity f V
      rw [indicator_of_mem hv,weight,indicator_of_mem hv]
      exact le_mul_of_one_le_left (tensorDensity_pos hf.pos V).le (boost_bounds H V).1
    change (lowEnergy K n).indicator (tensorDensity f) V ≤ weight K H V * tensorDensity f V
    rw [indicator_of_notMem hv,weight,indicator_of_notMem hv,zero_mul]
  refine (integral_mono hi (hj.const_mul 2) fun V =>
    mul_le_mul_of_nonneg_right (weight_bounds K H V).2 (tensorDensity_pos hf.pos V).le).trans_eq ?_
  rw [integral_const_mul,tensorDensity_mass_one hf.mass,mul_one]

theorem density_mass (hz : 0 < mass K H f n) :
    (∫ V : Configuration n, density K H f V) = 1 := by
  unfold density
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hz.ne'

theorem density_nonneg (hf : PositiveDensity f) (hz : 0 < mass K H f n)
    (V : Configuration n) : 0 ≤ density K H f V :=
  mul_nonneg (inv_pos.mpr hz).le (mul_nonneg (weight_bounds K H V).1 (tensorDensity_pos hf.pos V).le)

theorem density_out (h : V ∉ lowEnergy K n) (H : Set Velocity) (f : Velocity → ℝ) :
    density K H f V = 0 := by rw [density,weight,indicator_of_notMem h,zero_mul,mul_zero]

theorem density_symm (K : ℝ) (H : Set Velocity) (f : Velocity → ℝ) (n : ℕ) :
    ExchangeableDensity (density K H f : Configuration n → ℝ) := by
  intro e
  filter_upwards with V
  simp only [density,weight_perm K H V e,tensorDensity_permute]

theorem density_ratio (hf : PositiveDensity f) (K : ℝ) (H : Set Velocity)
    (V : Configuration n) :
    likelihood (density K H f) (tensorDensity f) V = (mass K H f n)⁻¹ * weight K H V := by
  rw [likelihood,density,← mul_assoc,mul_div_cancel_right₀ _ (tensorDensity_pos hf.pos V).ne']

end Packets.Static

end FengWangKac.Boltzmann
