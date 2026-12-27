import FengWangKac.BoltzmannProfileEntropy

/-! # Exponential control of discarded mass and entropy -/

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
local notation "Eₙ" => FengWangKac.energy

def tailError (c C a A : ℝ) := logCost c C A / energyTilt (bellScale C a) + 1

theorem TwoGaussians.tailError_pos (h : TwoGaussians f c C a A) : 0 < tailError c C a A := by
  have ht := bellScale_pos h.upper_pos h.decay
  exact add_pos (div_pos h.logCost_pos (by unfold energyTilt; positivity)) one_pos

theorem ParticleLaw.tail {g : Velocity → ℝ} (hF : ParticleLaw g C a F)
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A) :
    (∫ V in (lowEnergy (tailLevel C a) n)ᶜ, entropyDensity F (tensorDensity f) V) ≤
      tailError c C a A * exp (-2 * (n:ℝ)) := by
  have hs := profile_tail h.upper_pos h.decay n
  have hi := profile_energy (n := n) h.upper_pos h.decay
  have hj := profile_integrable (n := n) C h.decay
  refine (integral_mono_ae (hF.entropy_pair hf h).integrable.integrableOn
    h.envelope_integrable.integrableOn (ae_restrict_of_ae
      (hF.bounds.mono fun V hv => (le_abs_self _).trans (h.envelope hv)))).trans ?_
  unfold entropyEnvelope
  rw [integral_add (hi.const_mul _).integrableOn hj.integrableOn,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hs.2 h.logCost_pos.le) hs.1).trans_eq ?_
  unfold tailError
  ring

theorem GaussianDatum.retained_bound (hf : GaussianDatum f C a) (n : ℕ) :
    retained (lowEnergy (tailLevel C a) n) (tensorDensity f) ∈
      Icc (1-exp (-2 * (n:ℝ))) 1 := by
  let S := lowEnergy (tailLevel C a) n
  have hs := (lowEnergy_sector (tailLevel C a) n).measurable
  have hi := tensorDensity_integrable (N := n) hf.integrable
  have he := integral_add_compl hs hi
  rw [tensorDensity_mass_one hf.mass] at he
  have hn : 0 ≤ ∫ V in Sᶜ, tensorDensity f V :=
    integral_nonneg_of_ae (ae_restrict_of_ae ((hf.tensor_bounds n).mono fun _ hv => hv.1))
  have hu : (∫ V in Sᶜ, tensorDensity f V) ≤ exp (-2 * (n:ℝ)) :=
    (integral_mono_ae hi.integrableOn (profile_integrable C hf.decay).integrableOn
      (ae_restrict_of_ae ((hf.tensor_bounds n).mono fun _ hv => hv.2))).trans
      (profile_tail hf.amplitude hf.decay n).1
  rw [retained,integral_indicator hs]
  constructor <;> linarith

theorem GaussianDatum.retained_half (hf : GaussianDatum f C a) (hn : 2 ≤ n) :
    1/2 ≤ retained (lowEnergy (tailLevel C a) n) (tensorDensity f) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (hf.retained_bound n).1
  rw [neg_mul,Real.exp_neg]
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ exp (2*n) by linarith [Real.add_one_le_exp (2*n)])
  rw [one_div] at hh
  linarith

theorem GaussianDatum.retained_log (hf : GaussianDatum f C a) (hn : 2 ≤ n) :
    -log (retained (lowEnergy (tailLevel C a) n) (tensorDensity f)) ≤
      2 * exp (-2 * (n:ℝ)) := by
  let p := retained (lowEnergy (tailLevel C a) n) (tensorDensity f)
  have hh : 1/2 ≤ p := hf.retained_half hn
  have hp : 0 < p := by linarith
  change -log p ≤ _
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
  have he : 1-exp (-2 * (n:ℝ)) ≤ p := (hf.retained_bound n).1
  nlinarith [exp_pos (-2 * (n:ℝ))]

end FengWangKac.Boltzmann
