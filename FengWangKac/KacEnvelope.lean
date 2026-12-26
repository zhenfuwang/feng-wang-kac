import FengWangKac.ParticleEnvelope

/-!
# Gaussian comparison for a particle trajectory

The comparison is a property of the trajectory. It follows from the
construction by implicit time steps. No uniqueness enters the definition.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}

def KacEnvelope (F : ℝ → Configuration N → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ t, 0 ≤ t →
    ∀ᵐ V ∂volume, d * exp (-D * energy V) ≤ F t V ∧ F t V ≤ C * exp (-c * energy V)

theorem KacEnvelope.bounded (h : KacEnvelope F) :
    ∃ C > (0 : ℝ), ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, F t V ≤ C := by
  obtain ⟨C,hC,c,hc,D,_,d,_,he⟩ := h
  refine ⟨C,hC,?_⟩
  intro t ht
  filter_upwards [he t ht] with V hV
  exact hV.2.trans (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      ((Nat.cast_nonneg N).trans (energy_ge_count V)))))

theorem KacEnvelope.integrable_entropy (h : KacEnvelope F) (hF : IsWeakKacSolution F)
    (hi : Integrable (fun V => energy V * F 0 V)) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun V => F t V * log (F t V)) := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := h
  exact integrable_mul_log_of_energy_envelope hC hc hD hd (hF.integrable ht)
    (hF.preservesEnergyLaw ht id measurable_id hi).1 (he t ht)

end FengWangKac
