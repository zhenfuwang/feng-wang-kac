import FengWangKac.BoltzmannHardRadius
import FengWangKac.BoltzmannInitialCorrection
import FengWangKac.BoltzmannCorrectedBalance

/-! # Initial estimate for the optimized corrected entropy -/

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

def initialFactor (b : Angular) (c C a A : ℝ) :=
  3 + (1 + correctionWeight b c C A * (2 * (8/a)^2)) * windowFactor C a

theorem TwoGaussians.initialFactor_pos (h : TwoGaussians f c C a A) (hb : b.Cutoff) :
    0 < initialFactor b c C a A := by
  have h₁ := correction_nonneg hb c C h.exponent.le
  have h₂ := window_factor_nonneg h.upper_pos.le a
  unfold initialFactor
  positivity

theorem GaussianDatum.corrected_initial (hf : GaussianDatum f C a) (hp : PositiveDensity f)
    (h : TwoGaussians f c C a A) (hb : b.Cutoff) (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1) :
    correctedEntropy b s c C a A (hardRadius a n) (hf.low n) f ≤
      initialFactor b c C a A * (n:ℝ)^(-kappa s) := by
  have hw := correction_nonneg hb c C h.exponent.le
  have he := radius_error h.decay h.upper_pos.le hn hs hs'
  have h₀ := (hf.low_initial hp hn).trans (mul_le_mul_of_nonneg_left
    (exponential_rate hn hs hs') (by norm_num : (0:ℝ) ≤ 2))
  have h₁ := mul_le_mul_of_nonneg_left (hf.low_correction hp h hn (hardRadius_lower h.decay hn)) hw
  have h₂ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 1 + correctionWeight b c C A * (2 * (8/a)^2) by positivity)
  rw [correctedEntropy,initialFactor]
  linarith only [h₀,h₁,h₂]

theorem SectorLaw.restrict_self (hx : SectorLaw (lowEnergy K n) x) :
    restrictEnergy K x = x := by
  apply Lp.ext
  filter_upwards [restrictEnergy_ae K x,hx.support] with V hv hs
  rw [hv]
  by_cases hz : x V = 0
  · by_cases hm : V ∈ lowEnergy K n <;> simp [hm,hz]
  exact indicator_of_mem (hs hz) _

theorem SectorLaw.flow_cap (hx : SectorLaw (lowEnergy K n) x)
    (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t) (hd : pairCap K n ≤ D) :
    (h.form hn D).flow t x = (h.form hn (pairCap K n)).flow t x := by
  have he := h.stable hn ht hd x
  rw [hx.restrict_self] at he
  exact (hx.flow (lowEnergy_sector K n) hn (h D) ht).restrict_self.symm.trans he

end FengWangKac.Boltzmann
