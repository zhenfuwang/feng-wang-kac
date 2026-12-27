import FengWangKac.BoltzmannTwoGaussians

/-! # Explicit control of the gain moment when the Gaussian exponents differ -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}

def gaussianGainFactor (c C a A s : ℝ) :=
  C^2/(c^2)^s * (∫ p, pairBell ((a-s*A)*(1-s)⁻¹) p) ^ (1-s)

theorem gaussianGainFactor_nonneg (c C a A s : ℝ) : 0 ≤ gaussianGainFactor c C a A s :=
  mul_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _))
    (Real.rpow_nonneg (integral_nonneg fun _ => (exp_pos _).le) _)

theorem gain_power_transport {P X : ℝ} (hp : 0 < P) (hx : 0 ≤ X) (hs : s < 1) :
    P * (X/P) ^ (1-s)⁻¹ = (X / P^s) ^ (1-s)⁻¹ := by
  have hh : P^(1-s) * (X/P) = X / P^s := by
    rw [Real.rpow_sub hp,Real.rpow_one]
    field_simp
  rw [← hh,Real.mul_rpow (by positivity) (div_nonneg hx hp.le),
    Real.rpow_rpow_inv hp.le (sub_pos.mpr hs).ne']

theorem TwoGaussians.gain_power (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : W.pair.Bounded L) (hs : 0 < s) (hs' : s < 1) (p : Pair) :
    product f f p * relativeGain W f p ^ (1-s)⁻¹ ≤
      (L * (C^2/(c^2)^s)) ^ (1-s)⁻¹ * pairBell ((a-s*A)*(1-s)⁻¹) p := by
  have hm := sub_pos.mpr hs'
  have hL := hb.nonneg
  have hc := h.lower_pos
  rw [relativeGain,gain_power_transport (product_pos hf p) (averagedGain_nonneg W hf p) hs']
  refine (Real.rpow_le_rpow (div_nonneg (averagedGain_nonneg W hf p)
    (Real.rpow_nonneg (product_pos hf p).le _)) (h.gain_ratio_power hf hb hs p)
      (inv_nonneg.mpr hm.le)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (show 0 ≤ pairBell (a-s*A) p from (exp_pos _).le)]
  simp only [pairBell,← Real.exp_mul]
  congr 2
  ring

theorem TwoGaussians.gain_estimate (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : W.pair.Bounded L) (hs : 0 < s) (hs' : s < 1) (ha : s*A < a) :
    GainEstimate W hf s (L * gaussianGainFactor c C a A s) := by
  have hm := sub_pos.mpr hs'
  have hL := hb.nonneg
  have hc := h.lower_pos
  have hd := mul_pos (sub_pos.mpr ha) (inv_pos.mpr hm)
  have hi := (pairBell_integrable hd).const_mul ((L * (C^2/(c^2)^s)) ^ (1-s)⁻¹)
  let g := fun p => relativeGain W f p ^ (1-s)⁻¹
  have hg : AEStronglyMeasurable g volume := by
    have hv := (relativeGain_int hb hf).aemeasurable.pow_const (1-s)⁻¹
    have he : g =ᵐ[volume] hv.mk g := (pairReference_ae hf).mp hv.ae_eq_mk
    exact hv.measurable_mk.aestronglyMeasurable.congr he.symm
  have hh : Integrable (fun p => product f f p * g p) := by
    have hp : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
    refine hi.mono' (hp.1.mul hg) ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (mul_nonneg (product_pos hf p).le
      (Real.rpow_nonneg (relativeGain_nonneg W hf p) _))]
    exact h.gain_power hf hb hs hs' p
  refine ⟨(pairReference_integrable hf _).mpr hh,?_⟩
  have he := integral_mono hh hi (fun p => h.gain_power hf hb hs hs' p)
  rw [gainMoment,pairReference_integral]
  refine (Real.rpow_le_rpow (integral_nonneg fun p => mul_nonneg (product_pos hf p).le
    (Real.rpow_nonneg (relativeGain_nonneg W hf p) _)) he hm.le).trans_eq ?_
  rw [integral_const_mul,Real.mul_rpow (by positivity)
    (show 0 ≤ ∫ p, pairBell ((a-s*A)*(1-s)⁻¹) p from
      integral_nonneg fun _ => (exp_pos _).le),Real.rpow_inv_rpow (by positivity) hm.ne',
    gaussianGainFactor,mul_assoc]

end FengWangKac.Boltzmann
