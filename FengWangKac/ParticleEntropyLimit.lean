import FengWangKac.ParticleEntropyLimitCutoff
import FengWangKac.ParticleEnvelope

/-!
# Passing from compact energy weights to the weighted H-theorem

The production inequality for compact weights bounds the costs of an
increasing family of truncations by the corresponding endpoint drops.
Dominated convergence of the signed entropies keeps these bounds finite.
Monotone convergence then gives both time integrability and the full
inequality, without assuming joint measurability of the score in time
and configuration space.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N}

/-- Production for smooth compactly supported energy weights only. -/
def CompactKacEntropyProduction (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) →
    ∀ r t, 0 ≤ r → r ≤ t →
    IntervalIntegrable (fun s => weightedLoss ψ (F s) (A s)) volume r t ∧
    weightedEntropy ψ (F t) ≤ weightedEntropy ψ (F r) -
      ∫ s in r..t, weightedLoss ψ (F s) (A s)

namespace ParticleEntropyLimit

/-- A finite limit of the upper bounds precludes infinite mass in the
monotone limit. This is used with the time measure on a bounded interval. -/
theorem monotone_time_limit {μ : Measure ℝ} {X : ℕ → ℝ → ℝ} {Y : ℝ → ℝ}
    {a : ℕ → ℝ} {b : ℝ} (hi : ∀ n, Integrable (X n) μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hm : ∀ᵐ s ∂μ, Monotone fun n => X n s)
    (hl : ∀ᵐ s ∂μ, Tendsto (fun n => X n s) atTop (𝓝 (Y s)))
    (ha : Tendsto a atTop (𝓝 b))
    (hb : ∀ n, (∫ s, X n s ∂μ) ≤ a n) :
    Integrable Y μ ∧ (∫ s, Y s ∂μ) ≤ b := by
  have hnn : ∀ᵐ s ∂μ, ∀ n, 0 ≤ X n s := ae_all_iff.mpr hn
  have hy : 0 ≤ᵐ[μ] Y := by
    filter_upwards [hl, hnn] with s hs hs'
    exact ge_of_tendsto' hs hs'
  have hmY : AEStronglyMeasurable Y μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) hl
  have hlin : Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (X n s) ∂μ) atTop
      (𝓝 (∫⁻ s, ENNReal.ofReal (Y s) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (f := fun n s => ENNReal.ofReal (X n s)) (F := fun s => ENNReal.ofReal (Y s))
      (fun n => (hi n).aemeasurable.ennreal_ofReal) ?_ ?_
    · filter_upwards [hm] with s hs n m hnm
      exact ENNReal.ofReal_le_ofReal (hs hnm)
    · filter_upwards [hl] with s hs
      exact (ENNReal.continuous_ofReal.tendsto _).comp hs
  have hbound : (∫⁻ s, ENNReal.ofReal (Y s) ∂μ) ≤ ENNReal.ofReal b := by
    refine le_of_tendsto_of_tendsto' hlin ((ENNReal.continuous_ofReal.tendsto b).comp ha) ?_
    intro n
    simp only [Function.comp_apply, ← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hyi : Integrable Y μ := ⟨hmY, (hasFiniteIntegral_iff_ofReal hy).mpr
    (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hyi, le_of_tendsto_of_tendsto'
    (integral_tendsto_of_tendsto_of_monotone hi hyi hm hl) ha hb⟩

end ParticleEntropyLimit

open ParticleEntropyLimit

/-- Compact production implies the weighted law. Only the spatial
dissipation on almost every positive time slice needs to be integrable. -/
theorem WeightedKacEntropyLaw.of_compact (hF : IsWeakKacSolution F) (hN : 0 < N)
    (hf : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V)))
    (hd : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Integrable (dissipationDensity (F s) (A s)))
    (hp : CompactKacEntropyProduction F A) : WeightedKacEntropyLaw F A := by
  refine ⟨hf, ?_⟩
  intro ψ hc hb r t hr hrt
  let μ := volume.restrict (Ioc r t)
  let X := fun n s => weightedLoss (truncate ψ n) (F s) (A s)
  let Y := fun s => weightedLoss ψ (F s) (A s)
  let a := fun n => weightedEntropy (truncate ψ n) (F r) - weightedEntropy (truncate ψ n) (F t)
  have htest (n : ℕ) :=
    hp _ (smooth hc n) (compact ψ n) (ParticleEntropyLimit.range hb n) r t hr hrt
  have hi (n : ℕ) : Integrable (X n) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mp (htest n).1
  have hineq (n : ℕ) : (∫ s, X n s ∂μ) ≤ a n := by
    have h := (htest n).2
    rw [intervalIntegral.integral_of_le hrt] at h
    exact le_sub_comm.mp h
  have hadd : ∀ᵐ s ∂μ, Integrable (dissipationDensity (F s) (A s)) :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hs => lt_of_le_of_lt hr hs.1) hd
  have hpos (s : ℝ) (hs : s ∈ Ioc r t) :
      ∀ᵐ V ∂volume, 0 ≤ dissipationDensity (F s) (A s) V := by
    filter_upwards [hF.nonneg s (hr.trans hs.1.le)] with V hv
    exact div_nonneg (mul_nonneg (collisionForm_nonneg _ _) hv) (Nat.cast_pos.mpr hN).le
  have hn (n : ℕ) : 0 ≤ᵐ[μ] X n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    apply integral_nonneg_of_ae
    filter_upwards [hpos s hs] with V hv
    exact mul_nonneg (ParticleEntropyLimit.range hb n _ (energy_nonneg V)).1 hv
  have hm : ∀ᵐ s ∂μ, Monotone fun n => X n s := by
    filter_upwards [hadd, ae_restrict_mem measurableSet_Ioc] with s hi' hs n m hnm
    have hint k := weighted_integrable (smooth hc k) (ParticleEntropyLimit.range hb k) hi'
    refine integral_mono_ae (hint n) (hint m) ?_
    filter_upwards [hpos s hs] with V hv
    exact mul_le_mul_of_nonneg_right (mono hb (energy_nonneg V) hnm) hv
  have htend : ∀ᵐ s ∂μ, Tendsto (fun n => X n s) atTop (𝓝 (Y s)) :=
    hadd.mono fun _ hs => integral_limit hc hb hs
  have hlim := (entropy_limit hc hb (hf r hr)).sub (entropy_limit hc hb (hf t (hr.trans hrt)))
  obtain ⟨hyi,hyle⟩ := monotone_time_limit (a := a) (Y := Y) hi hn hm htend hlim hineq
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hrt).mpr hyi, ?_⟩
  rw [intervalIntegral.integral_of_le hrt]
  exact le_sub_comm.mp hyle

/-- For product data the two Gaussian envelopes give endpoint finiteness. -/
theorem WeightedKacEntropyLaw.of_compact_product {a : InitialBounds} {f : Velocity → ℝ}
    (hF : IsWeakKacSolution F) (hN : 0 < N) (hw : WeakKacWellPosed N)
    (hi : InitialDensity a f) (hproduct : F 0 = tensorDensity f)
    (hd : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), Integrable (dissipationDensity (F s) (A s)))
    (hp : CompactKacEntropyProduction F A) : WeightedKacEntropyLaw F A :=
  .of_compact hF hN (hF.integrable_mul_log hw hi hproduct) hd hp

end FengWangKac
