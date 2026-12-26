import FengWangKac.KacScoreLocalization
import FengWangKac.KacEntropyDecay

/-!
# Passing a weighted H-theorem to energy branches

An energy multiplier introduces an additive correction in the entropy.
It is constant in time by conservation of the entire energy law. The
collision form is unchanged by the added radial part of the score.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ}

def weightedEntropy (ψ : ℝ → ℝ) (F : Configuration N → ℝ) :=
  (∫ V, ψ (energy V) * (F V * log (F V))) / N

def weightedLoss (ψ : ℝ → ℝ) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) :=
  ∫ V, ψ (energy V) * dissipationDensity F A V

/-- The remaining entropy production input on the original, uncut law.
The test weights may vanish. No derivative of the weight occurs. -/
structure WeightedKacEntropyLaw (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) : Prop where
  finite : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V))
  production : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → (∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) →
    ∀ r t, 0 ≤ r → r ≤ t →
    IntervalIntegrable (fun s => weightedLoss ψ (F s) (A s)) volume r t ∧
    weightedEntropy ψ (F t) ≤ weightedEntropy ψ (F r) -
      ∫ s in r..t, weightedLoss ψ (F s) (A s)

variable {F : ℝ → Configuration N → ℝ} {A : ℝ → Configuration N → Configuration N}
  {ψ : ℝ → ℝ} {q : ℝ}

theorem WeightedKacEntropyLaw.full (h : WeightedKacEntropyLaw F A) :
    KacIntervalEntropyLaw F A := by
  have hh := h.production (fun _ => 1) contDiff_const fun _ _ => ⟨zero_le_one,le_rfl⟩
  simp only [weightedLoss, weightedEntropy, one_mul] at hh
  exact ⟨fun r t hr ht => (hh r t hr ht).1, fun r t hr ht => (hh r t hr ht).2⟩

private def branchCorrection (ψ : ℝ → ℝ) (q : ℝ) (s : ℝ) :=
  ψ s / q * log (ψ s / q)

private theorem local_entropy_split (hF : IsWeakKacSolution F)
    (h : WeightedKacEntropyLaw F A) (hm : Measurable ψ)
    (hψ : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) (hq : 0 < q) {t : ℝ} (ht : 0 ≤ t) :
    absoluteEntropy (localizedDensity (ψ ∘ energy) (F t) q) =
      weightedEntropy ψ (F t) / q + (∫ V, branchCorrection ψ q (energy V) * F 0 V) / N := by
  have hb (V : Configuration N) := hψ (energy V) ((Nat.cast_nonneg N).trans (energy_ge_count V))
  have hi := (h.finite t ht).bdd_mul' (hm.comp contDiff_energy.continuous.measurable).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun V => by
      rw [Function.comp_apply, Real.norm_of_nonneg (hb V).1]
      exact (hb V).2)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1/q)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hc : Measurable (branchCorrection ψ q) :=
    (hm.div_const q).mul (hm.div_const q).log
  have hj : Integrable (fun V => branchCorrection ψ q (energy V) * F 0 V) := by
    refine (hF.integrable le_rfl).bdd_mul'
      (hc.comp contDiff_energy.continuous.measurable).aestronglyMeasurable (c := M) ?_
    exact ae_of_all _ fun V => hM _ ⟨div_nonneg (hb V).1 hq.le,
      div_le_div_of_nonneg_right (hb V).2 hq.le⟩
  obtain ⟨hjt,he⟩ := hF.preservesEnergyLaw ht _ hc hj
  have hh (V : Configuration N) :
      localizedDensity (ψ ∘ energy) (F t) q V * log (localizedDensity (ψ ∘ energy) (F t) q V) =
      ψ (energy V) * (F t V * log (F t V)) / q + branchCorrection ψ q (energy V) * F t V := by
    have heq := entropyDensity_mul (fun W => ψ (energy W) / q) (F t) (fun _ => 1)
      (V := V) zero_lt_one
    simp only [entropyDensity, div_one] at heq
    rw [localizedDensity, Function.comp_apply, show ψ (energy V) * F t V / q =
      ψ (energy V) / q * F t V by ring, heq, branchCorrection]
    ring
  simp only [absoluteEntropy, hh, weightedEntropy]
  have hi' : Integrable (fun V => ψ (energy V) * (F t V * log (F t V)) / q) := hi.div_const q
  rw [integral_add hi' hjt, integral_div, he]
  ring

theorem WeightedKacEntropyLaw.localized (h : WeightedKacEntropyLaw F A)
    (hF : IsWeakKacSolution F) (hc : ContDiff ℝ ∞ ψ) (hψ : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hq : 0 < q) :
    KacIntervalEntropyLaw (fun t => localizedDensity (ψ ∘ energy) (F t) q)
      (fun t => localizedScore (ψ ∘ energy) (A t)) := by
  have he (s : ℝ) :
      dissipation (localizedDensity (ψ ∘ energy) (F s) q) (localizedScore (ψ ∘ energy) (A s)) =
        weightedLoss ψ (F s) (A s) / q := by
    simp only [dissipation, dissipationDensity_localized (hc.differentiable (by simp)),
      integral_div, weightedLoss]
  constructor
  · intro r t hr ht
    simp only [he]
    exact (h.production ψ hc hψ r t hr ht).1.div_const q
  · intro r t hr ht
    simp only [he, local_entropy_split hF h hc.continuous.measurable hψ hq (hr.trans ht),
      local_entropy_split hF h hc.continuous.measurable hψ hq hr, intervalIntegral.integral_div]
    have heq := div_le_div_of_nonneg_right (h.production ψ hc hψ r t hr ht).2 hq.le
    rw [sub_div] at heq
    linarith only [heq]

end FengWangKac
