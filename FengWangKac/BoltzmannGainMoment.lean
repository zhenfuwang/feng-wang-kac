import FengWangKac.BoltzmannPowerReversal

/-! # A fractional moment of the angularly averaged gain -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}
variable {s D : ℝ}

def averagedGain (W : Rate) (f : Velocity → ℝ) := angularMean W (outgoingMass f)

def relativeGain (W : Rate) (f : Velocity → ℝ) (p : Pair) :=
  averagedGain W f p / product f f p

def gainMoment (W : Rate) (hf : PositiveDensity f) (s : ℝ) :=
  (∫ p, relativeGain W f p ^ (1-s)⁻¹ ∂pairReference hf) ^ (1-s)

structure GainEstimate (W : Rate) (hf : PositiveDensity f) (s D : ℝ) : Prop where
  integrable : Integrable (fun p => relativeGain W f p ^ (1-s)⁻¹) (pairReference hf)
  bound : gainMoment W hf s ≤ D

theorem averagedGain_nonneg (W : Rate) (hf : PositiveDensity f) (p : Pair) :
    0 ≤ averagedGain W f p :=
  integral_nonneg fun _ => mul_nonneg (W.nonneg _) (product_pos hf _).le

theorem relativeGain_nonneg (W : Rate) (hf : PositiveDensity f) (p : Pair) :
    0 ≤ relativeGain W f p :=
  div_nonneg (averagedGain_nonneg W hf p) (product_pos hf _).le

theorem relativeGain_int (hb : W.pair.Bounded L) (hf : PositiveDensity f) :
    Integrable (relativeGain W f) (pairReference hf) := by
  rw [pairReference_integrable]
  simp only [relativeGain,mul_div_cancel₀ _ (product_pos hf _).ne']
  exact (W.pair.law_integrable.mp (outgoing_int hb hf)).integral_prod_left

theorem GainEstimate.nonneg (h : GainEstimate W hf s D) : 0 ≤ D :=
  (Real.rpow_nonneg (integral_nonneg fun p =>
    Real.rpow_nonneg (relativeGain_nonneg W hf p) _) _).trans h.bound

theorem fractional_holder {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (hs : 0 < s) (hs' : s < 1) (hu : Integrable u μ) (hv : Integrable v μ)
    (hx : ∀ z, 0 ≤ u z) (hy : ∀ z, 0 ≤ v z)
    (hi : Integrable (fun z => u z ^ (1-s)⁻¹) μ) :
    Integrable (fun z => u z * v z ^ s) μ ∧
      (∫ z, u z * v z ^ s ∂μ) ≤
        (∫ z, u z ^ (1-s)⁻¹ ∂μ) ^ (1-s) * (∫ z, v z ∂μ) ^ s := by
  have hc := Real.HolderConjugate.one_sub_inv_inv hs hs'
  have hm := moment_memLp (ae_of_all _ hx) hu hc.pos hi
  have hp : MemLp (fun z => v z ^ s) (ENNReal.ofReal s⁻¹) μ := by
    rw [← integrable_norm_rpow_iff (hv.aemeasurable.pow_const _).aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hc.symm.pos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc.symm.nonneg]
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (hy _) s),Real.rpow_rpow_inv (hy _) hs.ne']
    exact hv
  letI : ENNReal.HolderConjugate (ENNReal.ofReal (1-s)⁻¹) (ENNReal.ofReal s⁻¹) :=
    ENNReal.holderConjugate_iff.mpr hc.inv_add_inv_ennreal
  refine ⟨hm.integrable_mul hp,?_⟩
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg hc (ae_of_all _ hx)
    (ae_of_all _ fun z => Real.rpow_nonneg (hy z) s) hm hp
  simpa only [Real.rpow_rpow_inv (hy _) hs.ne',one_div,inv_inv] using he

theorem Profile.gap_moment (h : Profile F hf a b) (hb : W.pair.Bounded L)
    (hs : 0 < s) (hs' : s < 1) (hd : GainEstimate W hf s D) :
    let q := fun p => relativeGain W f p * profileGap a b p ^ s
    Integrable q (pairReference hf) ∧ (∫ p, q p ∂pairReference hf) ≤ D * pairExcess F f ^ s := by
  obtain ⟨hi,he⟩ := fractional_holder hs hs' (relativeGain_int hb hf) h.gap.1
    (relativeGain_nonneg W hf) (fun _ => gap_nonneg _ _) hd.integrable
  have hp : 0 ≤ ∫ p, profileGap a b p ∂pairReference hf := integral_nonneg fun _ => gap_nonneg _ _
  exact ⟨hi,he.trans (mul_le_mul hd.bound (Real.rpow_le_rpow hp h.gap.2 hs.le)
    (Real.rpow_nonneg hp _) hd.nonneg)⟩

end FengWangKac.Boltzmann
