import FengWangKac.KacProductExistence
import FengWangKac.KacFisherLaw

/-!
# Comparison using uniqueness only at the prescribed datum

For any weak solution with the prescribed initial law, uniqueness
identifies the constructed trajectory at each time separately.
The exceptional sets in configuration space may depend on time.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : ℝ → Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ}

def UniqueWeakKacFrom (F : ℝ → Configuration N → ℝ) : Prop :=
  ∀ {G : ℝ → Configuration N → ℝ}, IsWeakKacSolution G →
    F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t

theorem UniqueWeakKacFrom.gaussian (hw : UniqueWeakKacFrom F)
    {g : Velocity → ℝ} (hf : InitialDensity a g) (hi : F 0 = tensorDensity g) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ t, 0 ≤ t →
      ∀ᵐ V ∂volume, d * exp (-D * energy V) ≤ F t V ∧ F t V ≤ C * exp (-c * energy V) := by
  obtain ⟨G,hG,hg,C,hC,c,hc,D,hD,d,hd,he⟩ := hf.exists_bounded_kac N
  refine ⟨C,hC,c,hc,D,hD,d,hd,fun t ht => ?_⟩
  filter_upwards [hw hG (Filter.EventuallyEq.of_eq (hi.trans hg.symm)) t ht,he t ht] with V h h'
  rwa [h]

theorem UniformParticleFisher.entropy_inputs_of_unique (h : UniformParticleFisher F)
    (hN : 0 < N) (hF : IsWeakKacSolution F) (hw : UniqueWeakKacFrom F)
    (hf : InitialDensity a (f 0)) (hi : F 0 = tensorDensity (f 0)) :
    ∃ A, ParticleEntropyInputs f F A := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := hw.gaussian hf hi
  have hj (t) (ht : 0 ≤ t) : Integrable (fun V => F t V * log (F t V)) :=
    integrable_mul_log_of_energy_envelope hC hc hD hd (hF.integrable ht)
      (hF.integrable_energy_of_gaussian hi hf.pos hf.mass (ae_of_all _ hf.gaussian) ht) (he t ht)
  obtain ⟨A,hA,hl⟩ := h.weighted hN hF hC hc hD hd he hj
  exact ⟨A,hi,hF,hw,hA,hl⟩

end FengWangKac
