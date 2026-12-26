import FengWangKac.LandauLocalRates
import FengWangKac.LowEnergyEntropyFlow
import FengWangKac.LowEnergyEntropyPairs

/-!
# Lemma 3.4 for the energy-localized weak solution

The hypotheses are the classical Landau solution with local norm bounds
and a weak particle solution starting from the stated product law, with
uniqueness at that datum. Fisher propagation supplies a weak score at
every time. Localization preserves the equation and the absolute entropy
law on every subinterval. The logarithmic test gives equality for the
reference term. The resulting relative entropy estimate is an inequality,
with both terms separately time-integrable.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : ℝ → Velocity → ℝ}
  {σ : ℝ → Velocity → DiffusionFrame} {F : ℝ → Configuration N → ℝ}

/-- All terms in the weak entropy argument for the specific cutoff of
Section 3. The score A belongs to the full solution. The score in the
dissipation is the corresponding relative score on the low-energy branch. -/
structure LowEnergyEntropyEvolution (a : InitialBounds) (f : ℝ → Velocity → ℝ)
    (F : ℝ → Configuration N → ℝ) (A : ℝ → Configuration N → Configuration N) : Prop where
  full : ∀ t, 0 ≤ t → HasWeakScore (F t) (A t) ∧ normalizedParticleFisher (F t) (A t) ≤ a.I₀
  weak : IsWeakKacSolution (lowEnergyLaw a.L₀ F)
  support : ∀ t, Function.support (lowEnergyLaw a.L₀ F t) ⊆ lowEnergy (energyThreshold a.L₀) N
  entropy : ∀ t, 0 ≤ t → EntropyPair (lowEnergyLaw a.L₀ F t) (tensorDensity (f t))
  initial : normalizedEntropy (lowEnergyLaw a.L₀ F 0) (tensorDensity (f 0)) ≤
    2 / N * exp (-2 * (N:ℝ))
  score : ∀ t, 0 ≤ t → HasWeakScore (lowEnergyLaw a.L₀ F t)
      (absoluteScore (f t) (lowRelativeScore a.L₀ f A t)) ∧
    HasWeakRelativeScore (lowEnergyLaw a.L₀ F t) (f t) (lowRelativeScore a.L₀ f A t)
  absolute : KacIntervalEntropyLaw (lowEnergyLaw a.L₀ F)
    (fun t => absoluteScore (f t) (lowRelativeScore a.L₀ f A t))
  test : LogTensorTestLaw (lowEnergyLaw a.L₀ F) f
  relative : RelativeEntropyIntervalLaw (lowEnergyLaw a.L₀ F) f (lowRelativeScore a.L₀ f A)

theorem low_energy_entropy_evolution (hn : 0 < N) (hi : InitialDensity a (f 0))
    (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) (hF : IsWeakKacSolution F)
    (h₀ : F 0 = tensorDensity (f 0)) (hw : UniqueWeakKacFrom F) :
    ∃ A, LowEnergyEntropyEvolution a f F A := by
  obtain ⟨b,hb'⟩ := LandauUpperTrace.classical_inputs a
  have hf := hb' f (h.upper_trace hi hs hb)
  obtain ⟨A,hu,ha⟩ := hw.entropy_score hn hF hi h₀
  have hA := fun t ht => (ha t ht).1
  obtain ⟨hsc,hac⟩ := hu.low_score hn hf hA
  obtain ⟨hw',hs',hp,ht,hr⟩ := hu.low_law hn hf (hw.gaussian hi h₀) hA
  refine ⟨A,ha,hw',hs',hp,?_,hsc,hac,ht,hr⟩
  rw [lowEnergyLaw,h₀]
  exact normalizedEntropy_localized_of_gaussian hn a.gaussian_pos hi.pos hi.mass
    (ae_of_all _ hi.gaussian) (smoothCutoff_measurable _) (smoothCutoff_range _)
    (smoothCutoff_one _)

/-- The normalization of the relative dissipation is exactly the unordered
pair sum divided by N². The spatial integrals are finite almost everywhere
in positive time. -/
theorem LowEnergyEntropyEvolution.pair_formula {A : ℝ → Configuration N → Configuration N}
    (h : LowEnergyEntropyEvolution a f F A) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      dissipation (lowEnergyLaw a.L₀ F s) (lowRelativeScore a.L₀ f A s) =
        (∑ i, ∑ j ∈ Finset.Ioi i, ∫ V, pairCost V (lowRelativeScore a.L₀ f A s V) i j *
          lowEnergyLaw a.L₀ F s V) / (N : ℝ)^2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,h.relative.spatial] with s hs hd
  have h₀ := le_of_lt (show 0 < s from hs)
  exact (h.score s h₀).2.dissipation_eq_sum (h.weak.integrable h₀) (h.weak.nonneg s h₀) hd.1

/-- Lemma 3.4 in integrated form, with the normalized low-energy density
as in Definition 3.1. Both D and the integrated defect are integrable
in time. The weak relative score exists at every nonnegative time. -/
theorem low_energy_relative_entropy (hn : 0 < N) (hi : InitialDensity a (f 0))
    (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) (hF : IsWeakKacSolution F)
    (h₀ : F 0 = tensorDensity (f 0)) (hw : UniqueWeakKacFrom F) :
    ∃ P : ℝ → Configuration N → Configuration N, ∀ t : ℝ, 0 ≤ t →
      HasWeakRelativeScore (lowEnergyLaw a.L₀ F t) (f t) (P t) ∧
      0 ≤ dissipation (lowEnergyLaw a.L₀ F t) (P t) ∧
      IntervalIntegrable (fun s => dissipation (lowEnergyLaw a.L₀ F s) (P s)) volume 0 t ∧
      IntervalIntegrable (fun s => integratedDefect (f s) (lowEnergyLaw a.L₀ F s)) volume 0 t ∧
      normalizedEntropy (lowEnergyLaw a.L₀ F t) (tensorDensity (f t)) ≤
        normalizedEntropy (lowEnergyLaw a.L₀ F 0) (tensorDensity (f 0)) +
          ∫ s in (0:ℝ)..t, -dissipation (lowEnergyLaw a.L₀ F s) (P s) +
            integratedDefect (f s) (lowEnergyLaw a.L₀ F s) := by
  obtain ⟨A,u⟩ := low_energy_entropy_evolution hn hi h hs hb hF h₀ hw
  exact ⟨lowRelativeScore a.L₀ f A,fun t ht =>
    ⟨(u.score t ht).2,u.relative.nonneg t ht,u.relative.loss 0 t le_rfl ht,
      u.relative.defect 0 t le_rfl ht,u.relative.inequality 0 t le_rfl ht⟩⟩

end FengWangKac
