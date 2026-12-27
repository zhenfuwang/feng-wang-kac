import FengWangKac.BoltzmannCorrection

/-! # A closed differential estimate for the corrected entropy on a conserved sector -/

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

def correctedEntropy (b : Angular) (s c C a A R : ℝ) (F : Configuration n → ℝ)
    (f : Velocity → ℝ) :=
  normalizedEntropy F (tensorDensity f) + correctionWeight b c C A * expectation F (Pmoment R) +
    (n:ℝ)^(-kappa s) + windowError C a R

def correctedRate (b : Angular) (γ D K R c C A : ℝ) (F : Configuration n → ℝ)
    (f : Velocity → ℝ) (k : Fin n) :=
  hardEntropyRate b γ D F f k + correctionWeight b c C A *
    expectation F (master ((full b γ).below D) ((lowEnergy K n).indicator (Pmoment R)))

namespace SectorLaw

theorem psi_nonneg (hx : SectorLaw S x) (R : ℝ) : 0 ≤ expectation x (Pmoment R) :=
  integral_nonneg_of_ae (hx.nonneg.mono fun V hv => mul_nonneg hv (Pmoment_nonneg R V))

theorem entropy_le_corrected (hx : SectorLaw S x) (hb : b.Cutoff)
    (h : TwoGaussians f c C a A) (s R : ℝ) :
    normalizedEntropy x (tensorDensity f) ≤ correctedEntropy b s c C a A R x f := by
  have hp := mul_nonneg (correction_nonneg hb c C h.exponent.le) (hx.psi_nonneg R)
  have he := windowError_nonneg h.upper_pos.le a R
  have hn : 0 ≤ (n:ℝ)^(-kappa s) := by positivity
  rw [correctedEntropy]
  linarith only [hp,he,hn]

theorem corrected_at (hx : SectorLaw (lowEnergy K n) x) (hn : 2 ≤ n)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A) (hm : Measurable f)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (hK : 0 ≤ K) (hd : 2*R^2 ≤ D) (hD : pairCap K n ≤ D)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) (k : Fin n) :
    0 ≤ correctedEntropy b s c C a A R x f ∧
    correctedRate b γ D K R c C A x f k ≤
      growthFactor b γ c C a A s K * R^γ * correctedEntropy b s c C a A R x f := by
  have hS := lowEnergy_sector K n
  have hF := hx.entropy hS hf h
  have hw := (window_estimate hn hF hf h R).2
  rw [div_eq_inv_mul,inv_div] at hw
  exact ⟨hF.entropy_nonneg.trans (hx.entropy_le_corrected hb h s R),
    correction_growth hF.entropy_nonneg (hx.psi_nonneg R) (windowError_nonneg h.upper_pos.le a R)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.one_le_rpow hR hγ.le)
      (lowFactor_pos hb hs γ c C a A).le (highFactor_nonneg hb c C h.exponent.le) hb.mass_pos.le
      (correction_nonneg hb c C h.exponent.le) (povznerFactor_nonneg hb hK)
      (div_nonneg (by norm_num) h.decay.le) (correction_cancel b c C A)
      (hx.hard_split_rate hS hn hf h hm hb hγ hγ' hR hd hs hs' ha k)
      (hx.povzner_mean hn hb hγ hγ' hR hK hD) hw⟩

end SectorLaw
end FengWangKac.Boltzmann
