import FengWangKac.BoundedLogGenerator
import FengWangKac.MovingTestTime

/-!
# The logarithmic test for a bounded particle law

A uniform upper bound on the low-energy law allows direct domination
of all frozen generators on the energy sublevel. This avoids any spatial
differentiation of the particle density, including near the initial time.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {l L G H K : ℝ} {u : ℝ → Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ}

/-- The same integrable majorant works at all positive test times, even
when the density is evaluated at a different time. -/
theorem frozen_log_generator_of_bounded (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < u t v)
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H)
    (hbound : ∃ M : ℝ, ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, F t V ≤ M) :
    ∀ T, 0 < T → ∃ b : ℝ → ℝ, IntervalIntegrable b volume 0 T ∧
    ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      ContinuousOn (frozenGeneratorRate F (fun t => logTensor (u t)) s) (Ioc 0 T) ∧
      (∀ r ∈ Ioc 0 T, |frozenGeneratorRate F (fun t => logTensor (u t)) s r| ≤ b s) ∧
      Integrable (fun V => kacGenerator (logTensor (u s)) V * F s V) := by
  obtain ⟨M,hM⟩ := hbound
  obtain ⟨B,hi,hB⟩ := BoundedLog.generator_majorant N K G H
  let S := lowEnergy K N
  let Y (V : Configuration N) := B V * |M|
  have hY : Integrable Y (volume.restrict S) := hi.mul_const _
  intro T _
  refine ⟨fun _ => ∫ V in S, Y V, intervalIntegrable_const, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
  have hpos : 0 < s := hst.1
  let X (r : ℝ) (V : Configuration N) := kacGenerator (logTensor (u r)) V * F s V
  have hm (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      AEStronglyMeasurable (X r) (volume.restrict S) :=
    (integrableOn_kacGenerator_lowEnergy (smooth_logTensor hu hp hr) K).aestronglyMeasurable.mul
      (hF.integrable hpos.le).aestronglyMeasurable.restrict
  have hdom (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      ∀ᵐ V ∂volume.restrict S, ‖X r V‖ ≤ Y V := by
    filter_upwards [hB (u r) (hp r (le_of_lt hr)) (hb r hr),
      ae_restrict_of_ae (hM s hpos.le), ae_restrict_of_ae (hF.nonneg s hpos.le)] with V hv hmv hn
    unfold X Y
    rw [norm_mul, Real.norm_of_nonneg hn]
    exact mul_le_mul hv (hmv.trans (le_abs_self _)) hn ((norm_nonneg _).trans hv)
  have hz (r : ℝ) (V : Configuration N) (hV : V ∉ S) : X r V = 0 := by
    have hf : F s V = 0 := by_contra fun hf => hV (hs s hpos.le hf)
    simp only [X, hf, mul_zero]
  have he (r : ℝ) : frozenGeneratorRate F (fun t => logTensor (u t)) s r =
      ∫ V in S, X r V := (setIntegral_eq_integral_of_forall_compl_eq_zero (hz r)).symm
  refine ⟨?_, ?_, ?_⟩
  · have hc : ContinuousOn (fun r => ∫ V in S, X r V) (Ioi 0) := by
      refine continuousOn_of_dominated hm hdom hY ?_
      filter_upwards [ae_restrict_of_ae
        (BoundedLog.continuous_generator (N := N) hu (fun t ht => hp t ht.le))] with V hv
      exact hv.mul continuousOn_const
    exact (hc.mono Ioc_subset_Ioi_self).congr fun r _ => he r
  · intro r hr
    rw [he, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hY (hdom r hr.1)
  · have hsub : Function.support (X s) ⊆ S :=
      fun V hV => by_contra fun hv => hV (hz s V hv)
    exact (integrableOn_iff_integrable_of_support_subset hsub).mp (hY.mono' (hm s hpos)
      (hdom s hpos))

/-- The time-dependent logarithmic identity for a bounded, energy-localized
weak solution. The only derivative estimates concern the reference law. -/
theorem weak_logarithmic_test_of_bounded (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (h₀ : Continuous (u 0)) (ht : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hl : 0 < l) (hL : 0 < L) (hf : ∀ t, 0 ≤ t → GaussianProfile l L (u t))
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H) (he : ∀ t, 0 < t → LandauFluxEquationAt u t)
    (hbound : ∃ M : ℝ, ∀ t, 0 ≤ t → ∀ᵐ V ∂volume, F t V ≤ M) :
    LogTensorTestLaw F u := by
  have hp (t : ℝ) (h : 0 ≤ t) := (hf t h).pos
  have hg := frozen_log_generator_of_bounded hF hs hu hp hb hbound
  have hm := (movingTestData_logTensor (K := K) hu h₀ ht hl hL hf hb he hg).admits hF hs
  exact hm.log_law hp (fun r hr => (smooth_density_slice hu hr).differentiable (by simp))
    (fun r hr => (hb r hr).weightedFlux_diff ((hf r hr.le).fluxWeight hl hL)) he

end FengWangKac
