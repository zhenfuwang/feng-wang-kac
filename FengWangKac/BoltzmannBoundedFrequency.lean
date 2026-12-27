import FengWangKac.BoltzmannExtendedProduction

/-! # The bounded-frequency estimates on the full finite-gain domain -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal

/-- In terms of a representative of the first marginal, the gain is
`F₁(v) f(w) (P'/P)`. Existence of the profile follows from finite entropy. -/
def FiniteGain (W : Rate) (F : Configuration n → ℝ) {f : Velocity → ℝ}
    (hf : PositiveDensity f) : Prop :=
  ∃ u b, Profile F hf u b ∧ Integrable (mixedGain f u) W.pair.law

theorem mixedGain_eq (hf : PositiveDensity f) (u : Velocity → ℝ) (z : Event) :
    mixedGain f u z =
      singleDensity f u z.1.1 * f z.1.2 * gainRatio f z := by
  simp only [mixedGain,singleDensity,gainRatio,outgoingMass,product,before]
  field_simp [(hf.pos z.1.1).ne',(hf.pos z.1.2).ne']

theorem finiteGain_iff (he : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (hb : W.pair.Bounded L) (k : Fin n) :
    FiniteGain W F hf ↔ Integrable (fun V => F V * projection W f (V k)) := by
  constructor
  · rintro ⟨u,b,hp,hi⟩
    exact (hp.gain_iff hb k).mp hi
  intro hi
  obtain ⟨u,b,hp⟩ := profile_exists he hF hf hn
  exact ⟨u,b,hp,(hp.gain_iff hb k).mpr hi⟩

theorem bounded_frequency (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A)
    (hn : 2 ≤ n) (hb : W.pair.Bounded L)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) (hg : FiniteGain W F hf) (k : Fin n) :
    extendedProduction W F f k ≤
      (↑(productionConstant c C a A s * L *
        (normalizedEntropy F (tensorDensity f) + (n:ℝ) ^ (-kappa s))) : EReal) := by
  have hi := (finiteGain_iff he hF hf hn hb k).mp hg
  rcases h.production_cases he hf hF hn hb hi with ht|ht
  · rw [ht]
    exact bot_le
  rw [ht.extended]
  exact EReal.coe_le_coe_iff.mpr (ht.bounded he hF hf h hn hb hs hs' ha)

theorem root_frequency (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (h : TwoGaussians f c C a A)
    (hn : 2 ≤ n) (hb : W.pair.Bounded L) (hs : Integrable (squareGain W f))
    (hg : FiniteGain W F hf) (k : Fin n) :
    let H := normalizedEntropy F (tensorDensity f)
    extendedProduction W F f k ≤ (↑(6*L*H + (L + gainNorm W f)*√(6*H/n)) : EReal) := by
  intro H
  have hi := (finiteGain_iff he hF hf hn hb k).mp hg
  rcases h.production_cases he hf hF hn hb hi with ht|ht
  · rw [ht]
    exact bot_le
  rw [ht.extended]
  exact EReal.coe_le_coe_iff.mpr (ht.root he hF hf hn hb hs)

end FengWangKac.Boltzmann
