import FengWangKac.ParticleEnvelopeBounds
import FengWangKac.KacEntropyDecay

/-!
# Absolute entropy on the unlocalized trajectory

The Gaussian comparison bounds the logarithm by a constant plus a
multiple of the energy. This gives absolute integrability at every
time. Maxwellian entropy contraction and conservation of the energy
law then yield monotonicity of absolute entropy on each subinterval.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ}

/-- Both bounds are used. The lower envelope controls the negative
part of the logarithm and the upper envelope controls its positive part. -/
theorem integrable_mul_log_of_energy_envelope {P : Configuration N → ℝ} {C c D d : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hi : Integrable P) (he : Integrable (fun V => energy V * P V))
    (hb : ∀ᵐ V ∂volume, d * exp (-D * energy V) ≤ P V ∧ P V ≤ C * exp (-c * energy V)) :
    Integrable (fun V => P V * log (P V)) := by
  refine ((hi.const_mul (|log d| + |log C|)).add'' (he.const_mul D)).mono'
    (hi.aemeasurable.mul hi.aemeasurable.log).aestronglyMeasurable ?_
  filter_upwards [hb] with V hv
  have hE := (Nat.cast_nonneg N).trans (energy_ge_count V)
  have hp := (mul_pos hd (exp_pos _)).trans_le hv.1
  have hlo := log_le_log (mul_pos hd (exp_pos _)) hv.1
  have hup := log_le_log hp hv.2
  rw [log_mul hd.ne' (exp_pos _).ne', log_exp] at hlo
  rw [log_mul hC.ne' (exp_pos _).ne', log_exp] at hup
  have hlog : |log (P V)| ≤ |log d| + |log C| + D * energy V := by
    apply abs_le.mpr
    constructor
    · linarith only [hlo,neg_le_abs (log d),abs_nonneg (log C)]
    · linarith only [hup,le_abs_self (log C),abs_nonneg (log d),
        mul_nonneg hc.le hE,mul_nonneg hD.le hE]
  rw [norm_mul,Real.norm_of_nonneg hp.le,Real.norm_eq_abs,mul_comm (P V),← mul_assoc D,
    ← add_mul]
  exact mul_le_mul_of_nonneg_right hlog hp.le

/-- The absolute entropy finiteness field for the original trajectory. -/
theorem IsWeakKacSolution.integrable_mul_log (hF : IsWeakKacSolution F)
    (hw : WeakKacWellPosed N) (hf : InitialDensity a f) (hi : F 0 = tensorDensity f)
    (t : ℝ) (ht : 0 ≤ t) : Integrable (fun V => F t V * log (F t V)) := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,hb⟩ := hF.gaussian_envelope hw hf hi
  have he := hF.integrable_energy_of_gaussian hi hf.pos hf.mass (ae_of_all _ hf.gaussian) ht
  exact integrable_mul_log_of_energy_envelope hC hc hD hd (hF.integrable ht) he (hb t ht)

/-- Weak well-posedness suffices for entropy decay on product data. -/
theorem KacEntropyDecay.of_wellPosed (hF : IsWeakKacSolution F)
    (hw : WeakKacWellPosed N) (hf : InitialDensity a f) (hi : F 0 = tensorDensity f) :
    KacEntropyDecay F := by
  have ha := hF.integrable_mul_log hw hf hi
  have h₀ := hF.integrable_energy_of_gaussian hi hf.pos hf.mass (ae_of_all _ hf.gaussian) le_rfl
  have hm (t : ℝ) (ht : 0 ≤ t) :=
    (hF.preservesEnergyLaw ht).maxwellian_reference (hF.integrable le_rfl) h₀
  refine ⟨ha,?_⟩
  intro r hr t ht hrt
  obtain ⟨ir,er⟩ := maxwellian_entropy_split (ha r hr) (hm r hr).1
  obtain ⟨_,et⟩ := maxwellian_entropy_split (ha t ht) (hm t ht).1
  have h := (hF.contracts hw r t hr hrt ir).2
  rw [er,et,(hm r hr).2,(hm t ht).2] at h
  exact (sub_le_sub_iff_right _).mp h

end FengWangKac
