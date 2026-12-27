import FengWangKac.BoltzmannCorrectionTail

/-! # Conditioning the product initial law costs at most a factor of two -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}

theorem GaussianDatum.low_domination (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (hn : 2 ≤ n) : ∀ᵐ V ∂volume, hf.low n V ≤ 2 * tensorDensity f V := by
  have h : (retained (lowEnergy (tailLevel C a) n) (tensorDensity f))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (hf.retained_pos hn)]
    linarith [hf.retained_half hn]
  filter_upwards [hf.portion_ae (tailLevel C a) n] with V hv
  rw [low,hv,conditioned]
  have ht := (tensorDensity_pos hp.pos V).le
  by_cases hV : V ∈ lowEnergy (tailLevel C a) n
  · rw [indicator_of_mem hV]
    exact mul_le_mul_of_nonneg_right h ht
  rw [indicator_of_notMem hV,mul_zero]
  positivity

theorem GaussianDatum.low_correction (hf : GaussianDatum f C a)
    (hp : PositiveDensity f) (h : TwoGaussians f c C a A) (hn : 2 ≤ n) (hR : 1 ≤ R) :
    expectation (hf.low n) (Pmoment R) ≤ 2 * ((8/a)^2 * windowError C a R) := by
  obtain ⟨hi,hb⟩ := h.psi_moment hp hR
  obtain ⟨hg,he⟩ := tensor_sampleMean (n := n) (g := fun v => psi R (‖v‖^2))
    hp (by omega) hi
  have hl := (hf.low_law hp h hn).integrable_test
    ((lowEnergy_sector (tailLevel C a) n).psi_test hR)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he.le.trans hb) (by norm_num : (0:ℝ) ≤ 2))
  unfold expectation
  rw [← integral_const_mul]
  refine integral_mono_ae hl (hg.const_mul 2) ?_
  filter_upwards [hf.low_domination hp hn] with V hv
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv (Pmoment_nonneg R V)

end FengWangKac.Boltzmann
