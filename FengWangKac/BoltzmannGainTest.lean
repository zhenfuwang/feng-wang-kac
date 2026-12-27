import FengWangKac.BoltzmannGainMoment

/-! # Testing the angular gain and bounding an incoming cost by the frequency -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}
variable {s D : ℝ}

theorem gain_test (hb : W.pair.Bounded L) (hf : PositiveDensity f)
    {g : Pair → ℝ} (hm : Measurable g)
    (hi : Integrable (fun p => relativeGain W f p * g p) (pairReference hf)) :
    Integrable (fun z => outgoingMass f z * g (before z)) W.pair.law ∧
      (∫ z, outgoingMass f z * g (before z) ∂W.pair.law) =
        ∫ p, relativeGain W f p * g p ∂pairReference hf := by
  let u := fun z : Event => W.pair.rate z * outgoingMass f z
  have hu : Integrable u events := W.pair.law_integrable.mp (outgoing_int hb hf)
  have he (p : Pair) : product f f p * (relativeGain W f p * g p) =
      g p * rowMean surface u p := by
    rw [relativeGain,← mul_assoc,mul_div_cancel₀ _ (product_pos hf p).ne',mul_comm]
    rfl
  rw [pairReference_integrable] at hi
  simp only [he] at hi
  have hx (z : Event) : W.pair.rate z * (outgoingMass f z * g (before z)) = g z.1 * u z := by
    rw [← mul_assoc,mul_comm]
    rfl
  rw [Jump.law_integrable,Jump.law_integral,pairReference_integral]
  simp only [hx,he]
  have hv := weighted_positive hu (ae_of_all _ fun z => mul_nonneg (W.nonneg z)
    (product_pos hf _).le) hm hi
  exact ⟨hv,(weighted_row hv).2⟩

theorem Profile.gain_integral (h : Profile F hf a b) (hb : W.pair.Bounded L)
    (hs : 0 < s) (hs' : s < 1) (hd : GainEstimate W hf s D) :
    Integrable (gapGain s f a b) W.pair.law ∧
      (∫ z, gapGain s f a b z ∂W.pair.law) ≤ D * pairExcess F f ^ s := by
  have hm : Measurable (fun p => profileGap a b p ^ s) := by
    have hv : Measurable (product a a) :=
      (h.ma.comp measurable_fst).mul (h.ma.comp measurable_snd)
    exact ((h.mb.sqrt.sub hv.sqrt).pow_const (2:ℕ)).pow_const s
  obtain ⟨hi,he⟩ := h.gap_moment hb hs hs' hd
  obtain ⟨hj,hk⟩ := gain_test hb hf hm hi
  exact ⟨hj,hk.le.trans he⟩

theorem source_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {J : Jump μ} (hb : J.Bounded L) {u : α → ℝ} (hu : Integrable u μ)
    (hn : ∀ p, 0 ≤ u p) :
    (∫ z, u z.1 ∂J.law) ≤ L * ∫ p, u p ∂μ := by
  have hh : Integrable (fun p => J.frequency p * u p) μ :=
    hu.bdd_mul J.frequency_meas.aestronglyMeasurable
      ⟨L,fun p => (Real.norm_of_nonneg (J.frequency_nonneg p)).le.trans (hb.bound p)⟩
  rw [hb.source_integral hu,← integral_const_mul]
  exact integral_mono hh (hu.const_mul L) fun p =>
    mul_le_mul_of_nonneg_right (hb.bound p) (hn p)

theorem source_transfer {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {J : Jump μ} (hb : J.Bounded L) {u : α → ℝ} (hu : Integrable u μ)
    (hn : ∀ p, 0 ≤ u p) {y : ℝ} (he : y = ∫ p, u p ∂μ) :
    Integrable (fun z => u z.1) J.law ∧ (∫ z, u z.1 ∂J.law) ≤ L * y :=
  ⟨hb.source hu,(source_bound hb hu hn).trans_eq (congrArg (L * ·) he.symm)⟩

theorem frequency_test (hb : W.pair.Bounded L) (hf : PositiveDensity f)
    {g : Pair → ℝ} (hi : Integrable g (pairReference hf)) (hn : ∀ z, 0 ≤ g z) :
    Integrable (fun z => product f f z.1 * g z.1) W.pair.law ∧
      (∫ z, product f f z.1 * g z.1 ∂W.pair.law) ≤ L * ∫ p, g p ∂pairReference hf :=
  source_transfer (J := W.pair) (u := fun p => product f f p * g p)
    hb ((pairReference_integrable hf g).mp hi) (fun p => mul_nonneg (product_pos hf p).le (hn p))
    (pairReference_integral hf g)

end FengWangKac.Boltzmann
