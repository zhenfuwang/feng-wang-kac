import FengWangKac.Deviation
import FengWangKac.Macroscopic
import FengWangKac.RareEvent

/-!
# The exceptional set in Section 5.1

The thirteen scalar components of the weighted moments all have absolute value at
most one. Lemma 5.4 therefore holds with prefactor 26 for the maximum norm.
Combining it with Proposition 5.5 gives the entropy cost of the exceptional branch.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {δ : ℝ} {f : Velocity → ℝ}

theorem measurableSet_badConfigurations : MeasurableSet (badConfigurations f δ N) :=
  measurableSet_le measurable_const (continuous_macroEmpirical.dist continuous_const).measurable

theorem badConfigurations_eq_deviationEvent (hδ : 0 < δ) :
    badConfigurations f δ N = deviationEvent macroObservable f δ N :=
  Set.ext fun _ => mem_badConfigurations hδ

/-- Lemma 5.4. The estimate holds at each time with the same constants. -/
theorem badConfigurations_bound (hN : 0 < N) (hδ : 0 < δ)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1) :
    (∫ V in badConfigurations f δ N, tensorDensity f V) ≤
      26 * exp (-deviationRate δ * N) := by
  rw [badConfigurations_eq_deviationEvent hδ]
  have hcard : Fintype.card MacroIndex = 13 := by decide
  have h := deviationEvent_bound hN hδ (fun i => (continuous_macroObservable i).measurable)
    abs_macroObservable_le hf h1
  norm_num [hcard] at h ⊢
  exact h

namespace EntropyPair

variable {F : Configuration N → ℝ}

/-- Entropy controls the probability of a deviation under an arbitrary particle law. -/
theorem badConfigurations_mass_le (h : EntropyPair F (tensorDensity f)) (hN : 0 < N)
    (hδ : 0 < δ) (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1) :
    (∫ V in badConfigurations f δ N, F V) ≤
      rareEventConstant 26 (deviationRate δ) *
        (normalizedEntropy F (tensorDensity f) + 1 / N) :=
  h.rare_event_mass_le hN measurableSet_badConfigurations (by norm_num)
    (deviationRate_pos hδ) (badConfigurations_bound hN hδ hf h1)

/-- The bound used for a branch supported on exceptional configurations. -/
theorem badConfigurations_support_le (h : EntropyPair F (tensorDensity f)) (hN : 0 < N)
    (hδ : 0 < δ) (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1)
    (hsupp : F =ᵐ[volume.restrict (badConfigurations f δ N)ᶜ] 0) :
    1 ≤ rareEventConstant 26 (deviationRate δ) *
      (normalizedEntropy F (tensorDensity f) + 1 / N) :=
  (h.event_mass_one measurableSet_badConfigurations hsupp).symm.trans_le
    (h.badConfigurations_mass_le hN hδ hf h1)

end EntropyPair
end FengWangKac
