import FengWangKac.ParticleEntropyLimitCutoff
import FengWangKac.BoundedEntropyRatesFinite

/-!
# Compact energy tests for the bounded-density reduction

Only entropy monotonicity for compactly supported energy weights is
required. The left cutoff in the low-energy weight vanishes far into
the negative half-line and has no effect on any physical configuration.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}

def CompactEntropyContraction (F : ℝ → Configuration N → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) →
    ∀ r t, 0 ≤ r → r ≤ t → weightedEntropy ψ (F t) ≤ weightedEntropy ψ (F r)

/-- The original energy cutoff, extended compactly to negative energies. -/
def smoothLowWeight (L : ℝ) (N : ℕ) (e : ℝ) :=
  smoothCutoff L (e / N) * smoothTransition (1 + e)

theorem smoothLowWeight_smooth (L : ℝ) (N : ℕ) : ContDiff ℝ ∞ (smoothLowWeight L N) :=
  ((smoothCutoff_smooth L).comp (contDiff_id.div_const (N : ℝ))).mul
    (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem smoothLowWeight_compact (L : ℝ) (hN : 0 < N) : HasCompactSupport (smoothLowWeight L N) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 : ℝ)) (b := energyThreshold L * N))
  intro e he
  change smoothLowWeight L N e ≠ 0 at he
  constructor
  · by_contra! h
    exact he (by rw [smoothLowWeight, smoothTransition.zero_of_nonpos
      (by linarith : 1 + e ≤ 0), mul_zero])
  · by_contra! h
    have ht := (le_div_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mpr h.le
    exact he (by rw [smoothLowWeight, smoothCutoff_zero L _ ht, zero_mul])

theorem smoothLowWeight_eq (L : ℝ) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    smoothLowWeight L N x = smoothCutoff L (x / N) := by
  rw [smoothLowWeight, smoothTransition.one_of_one_le (le_add_of_nonneg_right hx), mul_one]

theorem smoothLowWeight_range (L : ℝ) (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    smoothLowWeight L N x ∈ Icc 0 1 := by
  rw [smoothLowWeight_eq L N hx]
  exact smoothCutoff_range _ _ (div_nonneg hx (Nat.cast_nonneg _))

theorem smoothLowWeight_energy (L : ℝ) (V : Configuration N) :
    smoothLowWeight L N (energy V) = energyCutoff (smoothCutoff L) V :=
  smoothLowWeight_eq L N (ParticleEntropyLimit.energy_nonneg V)

theorem smoothLowWeight_support (L : ℝ) (hN : 0 < N) :
    Function.support (smoothLowWeight L N ∘ energy (N := N)) ⊆ lowEnergy (energyThreshold L) N := by
  intro V hV
  by_contra h
  exact hV ((smoothLowWeight_energy L V).trans (energyCutoff_eq_zero hN (smoothCutoff_zero L) h))

theorem smoothLowWeight_tsupport (L : ℝ) (hN : 0 < N) :
    tsupport (smoothLowWeight L N ∘ energy (N := N)) ⊆ lowEnergy (energyThreshold L) N :=
  closure_minimal (smoothLowWeight_support L hN) (lowEnergy_isCompact _ _).isClosed

/-- The expression tested against the drop of weighted absolute entropy. -/
def LocalizedFlow.lowRate (s : LocalizedFlow N) (L C c R t : ℝ) :=
  s.retained L * (-(∫ V, logTestDensity (s.f t) (s.low L t) V) -
    C * R * (s.lowEntropy L t + 1 / N) - C * exp (-c * R ^ 2))

namespace CompactEntropyContraction

open ParticleEntropyLimit

/-- Signed endpoint integrability allows removal of the upper energy
cutoff without any statement about entropy production. -/
theorem weighted (h : CompactEntropyContraction F)
    (hi : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    {ψ : ℝ → ℝ} (hc : ContDiff ℝ ∞ ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) :
    AntitoneOn (fun s => weightedEntropy ψ (F s)) (Ici 0) := by
  intro r hr t ht hrt
  refine le_of_tendsto_of_tendsto' (entropy_limit hc hb (hi t ht)) (entropy_limit hc hb (hi r hr)) ?_
  exact fun n => h _ (smooth hc n) (compact ψ n) (ParticleEntropyLimit.range hb n) r t hr hrt

theorem decay (h : CompactEntropyContraction F)
    (hi : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V))) : KacEntropyDecay F := by
  have hh := h.weighted hi (ψ := fun _ => 1) contDiff_const (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  exact ⟨hi,by simpa only [weightedEntropy, one_mul, absoluteEntropy] using hh⟩

end CompactEntropyContraction
end FengWangKac
