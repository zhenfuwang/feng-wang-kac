import FengWangKac.BoltzmannProfileCost

/-! # Integrability and cancellation of the reversed fractional power -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}
variable {s D : ℝ}

def gapGain (s : ℝ) (f a : Velocity → ℝ) (b : Pair → ℝ) (z : Event) :=
  outgoingMass f z * profileGap a b (before z) ^ s

def reversedPower (s : ℝ) (f : Velocity → ℝ) (b : Pair → ℝ) (z : Event) :=
  outgoingMass f z * powerTest s (b (before z))

def powerDifference (s : ℝ) (f : Velocity → ℝ) (b : Pair → ℝ) (z : Event) :=
  reversedPower s f b (reversal z) - reversedPower s f b z

theorem outgoing_meas (hb : W.pair.Bounded L) (hf : PositiveDensity f) :
    AEStronglyMeasurable (outgoingMass f) W.pair.law := (outgoing_int hb hf).1

theorem power_meas (hb : W.pair.Bounded L) (hf : PositiveDensity f)
    (hm : Measurable b) (s : ℝ) :
    AEStronglyMeasurable (reversedPower s f b) W.pair.law := by
  have he : Measurable (fun z : Event => powerTest s (b (before z))) :=
    (measurable_const.mul ((hm.comp measurable_fst).pow_const s)).sub measurable_const
  exact (outgoing_meas hb hf).mul he.aestronglyMeasurable

namespace Profile

theorem mixed_sum_int (h : Profile F hf a b) (hb : W.pair.Bounded L)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn) :
    Integrable (fun z => (a (before z).1 + a (before z).2) * outgoingMass f z) W.pair.law := by
  have hg := (h.gain_iff hb _).mpr ht.first
  have hu := (pair_exchange_preserving W).integrable_comp_of_integrable hg
  apply (hg.add hu).congr
  filter_upwards with z
  simp only [Pi.add_apply,Function.comp_apply,mixedGain,before_exchange,Prod.fst_swap,
    outgoingMass,after_exchange,product_swap,add_mul]

theorem power_integrable (h : Profile F hf a b) (hb : W.pair.Bounded L)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (hi : Integrable (gapGain s f a b) W.pair.law) :
    Integrable (reversedPower s f b) W.pair.law := by
  have he := ((h.mixed_sum_int hb ht).add (hi.const_mul s⁻¹)).add
    ((outgoing_int hb hf).const_mul |s⁻¹-2|)
  refine he.mono' (power_meas hb hf h.mb s) ?_
  filter_upwards with z
  have hp : 0 ≤ outgoingMass f z := (product_pos hf _).le
  have h₀ := h.na (before z).1
  have h₁ := h.na (before z).2
  have h₂ := h.nb (before z)
  have ha := mul_le_mul_of_nonneg_left (fractional_gain h₀ h₁ h₂ hs hs') hp
  simp only [Real.norm_eq_abs,reversedPower,powerTest,Pi.add_apply,gapGain,profileGap,product]
  apply abs_le.mpr
  constructor
  · have hu := mul_nonneg hp (mul_nonneg (inv_nonneg.mpr hs.le) (Real.rpow_nonneg h₂ s))
    have hv := mul_nonneg (add_nonneg h₀ h₁) hp
    have hw := mul_nonneg (inv_nonneg.mpr hs.le) (mul_nonneg hp
      (Real.rpow_nonneg (gap_nonneg (b (before z)) (a (before z).1 * a (before z).2)) s))
    linarith only [hu,hv,hw,mul_le_mul_of_nonneg_right (le_abs_self (s⁻¹-2)) hp]
  linarith only [ha,mul_nonneg (abs_nonneg (s⁻¹-2)) hp]

theorem cancellation (h : Profile F hf a b) (hb : W.pair.Bounded L)
    {hn : 2 ≤ n} (ht : TrialTerms W F f hn)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (hi : Integrable (gapGain s f a b) W.pair.law) :
    Integrable (powerDifference s f b) W.pair.law ∧
      (∫ z, powerDifference s f b z ∂W.pair.law) = 0 := by
  have hp : MeasurePreserving reversal W.pair.law W.pair.law := W.pair.balanced
  have hv := h.power_integrable hb ht hs hs' hi
  have hu := hp.integrable_comp_of_integrable hv
  exact ⟨hu.sub hv,(integral_sub' hu hv).trans
    (sub_eq_zero.mpr (hp.integral_comp' (reversedPower s f b)))⟩

end Profile
end FengWangKac.Boltzmann
