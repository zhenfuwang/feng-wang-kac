import FengWangKac.BoltzmannEnergyWindow

/-! # The truncated kinetic moment B in the hard-potential estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {g : Velocity → ℝ}

theorem window_sum_bounds (R : ℝ) (V : Configuration n) :
    sampleSum (energyWindow R) V ∈ Icc 0 (totalKinetic V) := by
  constructor
  · exact Finset.sum_nonneg (s := Finset.univ) fun i _ => window_nonneg R (V i)
  change ∑ i, energyWindow R (V i) ≤ ∑ i, ‖V i‖^2
  exact Finset.sum_le_sum fun _ _ => (tailEnergy_bounds R (sq_nonneg _)).2

theorem Bmoment_nonneg (R : ℝ) (V : Configuration n) : 0 ≤ Bmoment R V :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (window_sum_bounds R V).1

theorem measurable_Bmoment (R : ℝ) : Measurable (Bmoment (n := n) R) :=
  measurable_sampleMean (measurable_window R)

theorem window_estimate (hn : 2 ≤ n) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A) (R : ℝ) :
    Integrable (fun V => F V * Bmoment R V) ∧
    expectation F (Bmoment R) ≤ (normalizedEntropy F (tensorDensity f) + windowError C a R) /
      (a/4) := by
  have hi : Integrable (fun V => F V * sampleSum (energyWindow R) V) := by
    apply (h.kinetic_integrable hf hF).mono'
      (hF.integrable_left.1.mul (measurable_sampleSum (measurable_window R)).aestronglyMeasurable)
    filter_upwards [hF.nonneg] with V hv
    have he := window_sum_bounds R V
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg hv he.1)]
    exact mul_le_mul_of_nonneg_left he.2 hv
  have ha : 0 < a/4 := div_pos h.decay (by norm_num)
  have hp := h.window_partition hf R
  exact ⟨sampleMean_int hi,(empirical_gibbs (by omega) hF ha hp.1 hi).trans
    (div_le_div_of_nonneg_right (add_le_add le_rfl hp.2) ha.le)⟩

end FengWangKac.Boltzmann
