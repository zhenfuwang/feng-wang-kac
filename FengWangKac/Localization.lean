import FengWangKac.EnergyTail
import FengWangKac.Entropy

/-!
# Localized initial data and conservation of branch masses

Section 3.1 of Feng and Wang, arXiv:2612.05077v1. The Gaussian bound
determines a threshold independent of the particle count. The initial
low-energy entropy estimate uses only the part of the cutoff equal to one.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {F₀ F : Configuration N → ℝ} {ξ : ℝ → ℝ}
variable {f : Velocity → ℝ} {L : ℝ}

/-- The retained mass `p_N` for a density and an energy cutoff. -/
def cutoffMass (ξ : ℝ → ℝ) (F : Configuration N → ℝ) : ℝ :=
  ∫ V, energyCutoff ξ V * F V

/-- Testing conservation of the energy distribution against the cutoff
shows that the initial normalizing constant is valid at every later time. -/
theorem PreservesEnergyLaw.cutoffMass_eq
    (hlaw : PreservesEnergyLaw F₀ F) (i₀ : Integrable F₀) (hc : Measurable ξ)
    (hξ : ∀ s, 0 ≤ s → ξ s ∈ Set.Icc (0 : ℝ) 1) :
    cutoffMass ξ F = cutoffMass ξ F₀ := by
  have hm : Measurable (energyCutoff (N := N) ξ) :=
    hc.comp (continuous_energy.measurable.div_const _)
  have hi : Integrable (fun V => energyCutoff ξ V * F₀ V) := by
    refine i₀.mono (hm.aestronglyMeasurable.mul i₀.aestronglyMeasurable) ?_
    filter_upwards with V
    have hx := hξ _ (div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V))
      (Nat.cast_nonneg N))
    rw [norm_mul, energyCutoff, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  exact (hlaw (fun x => ξ (x / N)) (hc.comp (measurable_id.div_const _)) hi).2

/-- The complementary high-energy mass `q_N` is conserved as well. -/
theorem PreservesEnergyLaw.complementary_mass_eq
    (hlaw : PreservesEnergyLaw F₀ F) (i₀ : Integrable F₀) (hc : Measurable ξ)
    (hξ : ∀ s, 0 ≤ s → ξ s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ V, (1 - energyCutoff ξ V) * F V) = ∫ V, (1 - energyCutoff ξ V) * F₀ V := by
  refine hlaw.cutoffMass_eq i₀ (ξ := fun s => 1 - ξ s) (measurable_const.sub hc) ?_
  intro s hs
  exact ⟨sub_nonneg.mpr (hξ s hs).2, sub_le_self _ (hξ s hs).1⟩

/-- The lost mass for product initial data is exponentially small. -/
theorem cutoffMass_tail_of_gaussian (hN : 0 < N) (hL : 0 < L)
    (hf : ∀ v, 0 ≤ f v) (hm : (∫ v, f v) = 1)
    (hgauss : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hc : Measurable ξ) (hξ : ∀ s, 0 ≤ s → ξ s ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ s, 0 ≤ s → s ≤ energyThreshold L - 1 → ξ s = 1) :
    1 - cutoffMass ξ (tensorDensity (N := N) f) ≤ exp (-2 * (N : ℝ)) := by
  have i₀ := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hF : ∀ᵐ V : Configuration N ∂volume, 0 ≤ tensorDensity f V :=
    ae_of_all _ (tensorDensity_nonneg hf)
  have iF := tensorDensity_integrable (N := N) i₀
  have htail := energy_tail_of_gaussian hL i₀ (ae_of_all _ hf) hgauss hF iF
    (PreservesEnergyLaw.refl _)
  exact (energyCutoff_mass hN hF iF (tensorDensity_mass_one hm) hc hξ hone).2.trans htail.1

/-- The initial low-energy estimate of Lemma 3.3, with explicit constants
and the actual retained mass of the tensorized initial density. -/
theorem normalizedEntropy_localized_of_gaussian (hN : 0 < N) (hL : 0 < L)
    (hf : ∀ v, 0 < f v) (hm : (∫ v, f v) = 1)
    (hgauss : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L))
    (hc : Measurable ξ) (hξ : ∀ s, 0 ≤ s → ξ s ∈ Set.Icc (0 : ℝ) 1)
    (hone : ∀ s, 0 ≤ s → s ≤ energyThreshold L - 1 → ξ s = 1) :
    normalizedEntropy (N := N)
      (localizedDensity (energyCutoff ξ) (tensorDensity f)
        (cutoffMass (N := N) ξ (tensorDensity f)))
      (tensorDensity f) ≤ 2 / N * exp (-2 * (N : ℝ)) := by
  have htail := cutoffMass_tail_of_gaussian hN hL (fun v => (hf v).le) hm hgauss hc hξ hone
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact normalizedEntropy_localized_tensor (c := 2) (by linarith) htail rfl hξ hf
    (Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero))

end FengWangKac
