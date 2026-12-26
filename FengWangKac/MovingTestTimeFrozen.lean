import FengWangKac.MovingTestTimeData
import FengWangKac.WeakLocalizationGenerator

/-!
# Frozen weak tests on bounded energy shells

The energy cutoff commutes almost everywhere with the generator. This
allows arbitrary smooth spatial tests in the weak law. Their expectations
are continuous right up to the initial time.
-/

noncomputable section

open MeasureTheory Set Real Metric
open scoped ContDiff

namespace FengWangKac.IsWeakKacSolution

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {K : ℝ}

/-- The weak equation for a smooth test with unrestricted growth, when
the density vanishes outside a fixed energy sublevel. -/
theorem weak_of_lowEnergy (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    {ψ : Configuration N → ℝ} (hψ : ContDiff ℝ ∞ ψ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable (fun V => kacGenerator ψ V * F s V)) ∧
    IntervalIntegrable (fun s => ∫ V, kacGenerator ψ V * F s V) volume 0 t ∧
    (∫ V, ψ V * F t V) =
      (∫ V, ψ V * F 0 V) + ∫ s in (0 : ℝ)..t, ∫ V, kacGenerator ψ V * F s V := by
  let g := fun x : ℝ => smoothTransition (K * N + 2 - x)
  have hg : ContDiff ℝ ∞ g := smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  let χ : Configuration N → ℝ := g ∘ energy
  have hk : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (√(K * N + 2))) ?_
    intro V hV
    have he : energy V ≤ K * N + 2 :=
      le_of_not_gt fun h => hV (smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
    rw [mem_closedBall, dist_zero_right]
    have hn := (norm_sq_le_energy V).trans he
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hn)).mpr hn
  have hχ (s : ℝ) (hs' : 0 ≤ s) (V : Configuration N) (hV : F s V ≠ 0) :
      g (energy V) = 1 := by
    have he : energy V ≤ K * N := hs s hs' hV
    exact smoothTransition.one_of_one_le (by linarith)
  have heq (s : ℝ) (hs' : 0 ≤ s) :
      (∫ V, (χ * ψ) V * F s V) = ∫ V, ψ V * F s V := by
    apply integral_congr_ae
    filter_upwards with V
    by_cases hV : F s V = 0
    · simp [hV]
    · simp [χ,hχ s hs' V hV]
  have hge (s : ℝ) (hs' : 0 ≤ s) :
      (fun V => kacGenerator (χ * ψ) V * F s V) =ᵐ[volume]
        (fun V => kacGenerator ψ V * F s V) := by
    filter_upwards [kacGenerator_mul_energy_ae (hg.differentiable (by simp)) hψ] with V he
    by_cases hV : F s V = 0
    · simp [hV]
    · simp [χ,he,hχ s hs' V hV]
  have htime : (fun s => ∫ V, kacGenerator (χ * ψ) V * F s V) =ᵐ[volume.restrict (uIoc 0 t)]
      (fun s => ∫ V, kacGenerator ψ V * F s V) := by
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    exact integral_congr_ae (hge s hs'.1.le)
  obtain ⟨hi,hj,he⟩ := hF.weak (χ * ψ) ((hg.comp contDiff_energy).mul hψ)
    (hk.mul_right) t ht
  refine ⟨?_,hj.congr_ae htime,?_⟩
  · filter_upwards [hi, ae_restrict_mem measurableSet_Icc] with s hi' hs'
    exact hi'.congr (hge s hs'.1)
  · rw [heq t ht, heq 0 le_rfl, intervalIntegral.integral_congr_ae_restrict htime] at he
    exact he

/-- Every smooth observable has continuous expectation on bounded time
intervals, including the left endpoint. -/
theorem continuous_integral_of_lowEnergy (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    {ψ : Configuration N → ℝ} (hψ : ContDiff ℝ ∞ ψ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun s => ∫ V, ψ V * F s V) (Icc 0 T) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (hF.weak_of_lowEnergy hs hψ hT).2.1
  have hc := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi)
  apply ((continuousOn_const (c := ∫ V, ψ V * F 0 V)).add hc).congr
  intro s hs'
  simpa only [intervalIntegral.integral_of_le hs'.1] using
    (hF.weak_of_lowEnergy hs hψ hs'.1).2.2

/-- Frozen spatial increment on a subinterval of the weak evolution. -/
theorem increment_of_lowEnergy (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    {ψ : Configuration N → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun s => ∫ V, kacGenerator ψ V * F s V) (Ioc a b) ∧
    (∫ s in Ioc a b, ∫ V, kacGenerator ψ V * F s V) =
      (∫ V, ψ V * F b V) - ∫ V, ψ V * F a V := by
  obtain ⟨_,hi,he⟩ := hF.weak_of_lowEnergy hs hψ ha
  obtain ⟨_,hj,hf⟩ := hF.weak_of_lowEnergy hs hψ (ha.trans hab)
  have hk := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).mp hj).mono_set
    (Ioc_subset_Ioc_left (b := b) ha)
  refine ⟨hk,?_⟩
  rw [hf, he, ← intervalIntegral.integral_add_adjacent_intervals hi
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hk),
    intervalIntegral.integral_of_le hab]
  ring

end FengWangKac.IsWeakKacSolution
