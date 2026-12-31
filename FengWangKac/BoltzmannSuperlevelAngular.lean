import FengWangKac.BoltzmannSuperlevelSpin
import FengWangKac.BoltzmannGrazingMass

/-! # The angular cancellation in the upper-level balance -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

def amount (γ M : ℝ) (f : Velocity → ℝ) :=
  ∫ z, load M f z ∂(spinLaw γ).prod volume

theorem amount_nn (hf : Density f) (γ M : ℝ) : 0 ≤ amount γ M f :=
  integral_nonneg (load_nn hf M)

theorem incoming_integral (hf : Density f) (hc : b.Cutoff)
    (hi : Integrable (load M f) ((spinLaw γ).prod volume)) :
    Integrable (incoming M f) (full b γ).law ∧
      (∫ e, incoming M f e ∂(full b γ).law) = amount γ M f * b.mass := by
  have hm : Measurable (incoming M f) :=
    ((gate_meas hf.measurable M).comp measurable_fst.fst).mul
      (hf.measurable.comp measurable_fst.snd)
  have hn (e : Event) : 0 ≤ incoming M f e :=
    mul_nonneg (gate_mem _ _ _).1 (hf.nonneg _)
  have ha := amount_nn hf γ M
  have hb := hc.mass_pos
  have hK : 0 ≤ amount γ M f * b.mass := mul_nonneg ha hb.le
  have he : (∫⁻ e, ENNReal.ofReal (incoming M f e) ∂(full b γ).law) =
      ENNReal.ofReal (amount γ M f * b.mass) := by
    rw [law_spin _ _ hm.ennreal_ofReal]
    simp_rw [incoming_spin]
    rw [lintegral_const,angleMeasure_mass hc,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (load_nn hf M)),
      ENNReal.ofReal_mul ha]
    rfl
  have hh := expected_extended hm hn hK he.le
  rw [← ofReal_integral_eq_lintegral_ofReal hh.integrable (ae_of_all _ hn)] at he
  exact ⟨hh.integrable,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) hK).mp he⟩

theorem outgoing_integral (hf : Density f) (hc : b.Cutoff) (hb : b.Folded) (hγ : VerySoft γ)
    (hi : Integrable (load M f) ((spinLaw γ).prod volume)) :
    Expected (full b γ).law (outgoingMass M f) (amount γ M f * (b.mass + 2*b.betaTwo)) := by
  have hm : Measurable (outgoingMass M f) :=
    ((gate_meas hf.measurable M).comp measurable_fst.fst).mul
      (hf.measurable.comp continuous_outgoing.measurable.snd)
  have hn (e : Event) : 0 ≤ outgoingMass M f e :=
    mul_nonneg (gate_mem _ _ _).1 (hf.nonneg _)
  have ha := amount_nn hf γ M
  have hb' := hc.mass_pos
  have ht := b.second_pos
  haveI := hc.angleFinite
  have hh : Expected (angleMeasure b) (fun _ => (1:ℝ)) b.mass := by
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,Measure.real,angleMeasure_mass hc,ENNReal.toReal_ofReal hb'.le,
      smul_eq_mul,mul_one]
  have hz := (hh.add ((angleMeasure_expected b).scale zero_le_two)).scale ha
  refine expected_extended hm hn (by positivity) ?_
  rw [law_spin _ _ hm.ennreal_ofReal]
  refine le_trans ?_ (extended_expected
    (fun s => mul_nonneg ha (add_nonneg zero_le_one
      (mul_nonneg zero_le_two (sq_nonneg _)))) hz)
  apply lintegral_mono_ae
  filter_upwards [angleMeasure_range hb] with s hs
  obtain ⟨hi',he⟩ := outgoing_spin hf hγ hi hs
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => hn _),he]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm (gainFactor _ _)]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [(le_abs_self _).trans (FoldAngle.gain_defect hs hγ)]) ha

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
