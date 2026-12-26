import FengWangKac.FrozenSpatial
import FengWangKac.MovingTestTimeData

/-!
# Continuity and local domination for time-dependent logarithmic tests

The spatial bound uses the absolute dissipation at time s, independent
of the frozen time u. Its integral is finite by the kinetic entropy law.
-/

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {G H K : ℝ} {u : ℝ → Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ} {A : ℝ → Configuration N → Configuration N}

private theorem continuousOn_frozenPairing
    (ht : ∀ v, ContinuousOn (fun t => logGradient (u t) v) (Ioi 0)) (V p : Configuration N) :
    ContinuousOn (fun t => frozenPairing (u t) V p) (Ioi 0) := by
  apply ContinuousOn.div_const
  refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
  have hd := (ht (V i)).sub (ht (V j))
  exact continuousOn_const.inner (continuousOn_const.smul
    (hd.sub (((continuousOn_const.inner (𝕜 := ℝ) hd).div_const _).smul continuousOn_const)))

theorem frozen_log_generator (hN : 0 < N) (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    (ha : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasWeakScore (F t) (A t) ∧ Integrable (dissipationDensity (F t) (A t)))
    (he : AbsoluteEntropyLaw F A) (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hc : ∀ t, 0 < t → ContDiff ℝ 1 (logGradient (u t)))
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H)
    (ht : ∀ v, ContinuousOn (fun t => logGradient (u t) v) (Ioi 0)) :
    ∀ T, 0 < T → ∃ b : ℝ → ℝ, IntervalIntegrable b volume 0 T ∧
    ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      ContinuousOn (frozenGeneratorRate F (fun t => logTensor (u t)) s) (Ioc 0 T) ∧
      (∀ r ∈ Ioc 0 T, |frozenGeneratorRate F (fun t => logTensor (u t)) s r| ≤ b s) ∧
      Integrable (fun V => kacGenerator (logTensor (u s)) V * F s V) := by
  intro T hT
  let C := frozenConstant N K G H
  refine ⟨fun s => (N : ℝ) * dissipation (F s) (A s) + C,
    ((he.time_integrable T hT.le).const_mul _).add intervalIntegrable_const, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ha] with s hst hsc
  have hpos := hst.1
  have h0 := hpos.le
  have hi := hF.integrable h0
  have hsup := hs s h0
  have hfr (r : ℝ) (hr : 0 < r) := hsc.1.frozen hN hi (hF.nonneg s h0) hsup
    (hp r hr) (hc r hr) (hb r hr)
  let X (r : ℝ) (V : Configuration N) := frozenPairing (u r) V (A s V) * F s V
  let Y (V : Configuration N) := (N : ℝ) * dissipationDensity (F s) (A s) V + C * F s V
  have iY : Integrable Y := (hsc.2.const_mul _).add (hi.const_mul _)
  have hY (r : ℝ) (hr : 0 < r) : ∀ᵐ V ∂volume, ‖X r V‖ ≤ Y V := by
    filter_upwards [hF.nonneg s h0] with V hv
    by_cases hz : F s V = 0
    · simp [X,Y,dissipationDensity,hz]
    unfold X
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv]
    refine (mul_le_mul_of_nonneg_right ((hb r hr).frozenPairing_le (hsup hz) (A s V)) hv).trans_eq ?_
    unfold Y C dissipationDensity
    rw [mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0), add_mul]
  refine ⟨?_, ?_, (hfr s hpos).1⟩
  · have hcont : ContinuousOn (fun r => ∫ V, X r V) (Ioi 0) :=
      continuousOn_of_dominated (fun r hr => (hfr r hr).2.1.aestronglyMeasurable) hY iY
        (ae_of_all _ fun V => (continuousOn_frozenPairing ht V (A s V)).mul continuousOn_const)
    exact (hcont.neg.mono Ioc_subset_Ioi_self).congr fun r hr => (hfr r hr.1).2.2
  · intro r hr
    rw [frozenGeneratorRate, (hfr r hr.1).2.2, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le iY (hY r hr.1)).trans_eq ?_
    unfold Y
    rw [integral_add (hsc.2.const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul, hF.mass s h0, mul_one, dissipation]

end FengWangKac
