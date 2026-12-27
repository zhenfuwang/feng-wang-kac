import FengWangKac.BoltzmannGainTest

/-! # The conditional production estimate before averaging in the prefix length -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}
variable {s D : ℝ}

def fluxUpper (s : ℝ) (f a : Velocity → ℝ) (b : Pair → ℝ) (z : Event) :=
  incomingMass f z * profileCost s a b (before z) +
    s⁻¹ * gapGain s f a b z + powerDifference s f b z

def trialBound (L D s : ℝ) (F : Configuration n → ℝ) (f : Velocity → ℝ) :=
  L * incomingBound s F f + s⁻¹ * (D * pairExcess F f ^ s)

theorem conditionalFlux_ratio (hf : PositiveDensity f) (a : Velocity → ℝ) (b : Pair → ℝ)
    (z : Event) :
    conditionalFlux f a b z =
      incomingMass f z * b (before z) * log (b (after z) / b (before z)) -
        (a (before z).1 + a (before z).2) * (outgoingMass f z - incomingMass f z) := by
  rw [conditionalFlux,projectedLog,logJump,pairDensity,pairDensity,gainRatio,
    div_div_div_comm,mul_div_cancel_left₀ _ (product_pos hf _).ne',
    mul_div_cancel_left₀ _ (product_pos hf _).ne']
  rfl

theorem Profile.flux_le (h : Profile F hf a b) (hs : 0 < s) (hs' : 2*s ≤ 1)
    (z : Event) (hz : 0 < b (before z) → 0 < b (after z)) :
    conditionalFlux f a b z ≤ fluxUpper s f a b z := by
  rw [conditionalFlux_ratio hf,fluxUpper,powerDifference,reversedPower,reversedPower,
    before_reverse,show outgoingMass f (reversal z) = incomingMass f z by
      rw [outgoingMass,after_reverse]; rfl]
  exact power_flux (product_pos hf _).le (product_pos hf _).le
    (h.na _) (h.na _) (h.nb _) (h.nb _) hz hs hs'

theorem Profile.flux_upper (h : Profile F hf a b) (hb : W.pair.Bounded L)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (hd : GainEstimate W hf s D) :
    Integrable (fluxUpper s f a b) W.pair.law ∧
      (∫ z, fluxUpper s f a b z ∂W.pair.law) ≤ trialBound L D s F f := by
  obtain ⟨hu,he⟩ := h.incoming_cost s
  obtain ⟨hi,hi'⟩ := frequency_test hb hf hu (h.cost_nonneg hs (by linarith))
  obtain ⟨hg,hg'⟩ := h.gain_integral hb hs (by linarith) hd
  obtain ⟨hp,hp'⟩ := h.cancellation hb ht hs hs' hg
  have hm := hg.const_mul s⁻¹
  refine ⟨(hi.add hm).add hp,?_⟩
  unfold fluxUpper incomingMass before
  rw [integral_add (hi.add'' hm) hp,integral_add hi hm,integral_const_mul,hp',add_zero]
  exact add_le_add (hi'.trans (mul_le_mul_of_nonneg_left he hb.nonneg))
    (mul_le_mul_of_nonneg_left hg' (inv_nonneg.mpr hs.le))

theorem fractional_trial (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hb : W.pair.Bounded L)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (hd : GainEstimate W hf s D) :
    trial W f n F ≤ trialBound L D s F f := by
  obtain ⟨a,b,h⟩ := profile_exists he hF hf hn
  obtain ⟨hi,hu⟩ := h.flux_upper hb ht hs hs' hd
  exact (h.trial_le hb ht hi (ae_of_all _ (h.flux_le hs hs'))).trans hu

end FengWangKac.Boltzmann
