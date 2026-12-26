import FengWangKac.MovingTestTimeCore
import FengWangKac.MovingTestTimeFrozen
import FengWangKac.MovingTestTimeDerivative

/-!
# The moving test identity from the weak Kac equation

The weak formulation is used only with fixed compactly supported smooth
tests. On a bounded energy shell this suffices for a moving test with an
integrable majorant for its frozen generator and a uniformly bounded time
derivative. Neither the generator nor the derivative is evaluated at the
initial time in the proof of the identity.
-/

noncomputable section

open MeasureTheory Set

namespace FengWangKac.MovingTestData

variable {N : ℕ} {F φ : ℝ → Configuration N → ℝ} {K T : ℝ}

private theorem rectangle (h : MovingTestData F φ K) (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    {B : ℝ} (hb : ∀ t ∈ Ioc 0 T, ∀ V ∈ lowEnergy K N, |testTimeDerivative φ t V| ≤ B) :
    MovingTestTime.RectangleLaw (fun s u => ∫ V, φ u V * F s V)
      (frozenGeneratorRate F φ) (derivativeRate F φ) T := by
  intro a b ha hab hT
  obtain ⟨hi,he⟩ := hF.increment_of_lowEnergy hs (h.smooth b (ha.trans_lt hab)) ha hab.le
  obtain ⟨hj,hf⟩ := h.increment_test hF hs ha hab.le hT hb
  refine ⟨hi.add hj,?_⟩
  unfold frozenGeneratorRate
  rw [integral_add hi hj,he,hf]
  ring

private theorem positive_time (h : MovingTestData F φ K) (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N) (hT : 0 < T) :
    IntervalIntegrable (movingTestRate F φ) volume 0 T ∧
    (∫ V, φ T V * F T V) =
      (∫ V, φ 0 V * F 0 V) + ∫ s in (0 : ℝ)..T, movingTestRate F φ s := by
  obtain ⟨B,_,hB⟩ := h.derivative_bound T hT
  obtain ⟨b,hb,hG⟩ := h.generator T hT
  have hm : IntegrableOn (fun s => b s + B) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hb.add intervalIntegrable_const)
  have hd := MovingTestTime.diagonal hT (h.rectangle hF hs hB) hm
  have hdiag : IntegrableOn (fun s => frozenGeneratorRate F φ s s + derivativeRate F φ s s)
      (Ioc 0 T) ∧ (∫ s in Ioc 0 T, frozenGeneratorRate F φ s s + derivativeRate F φ s s) =
      (∫ V, φ T V * F T V) - ∫ V, φ 0 V * F 0 V := by
    apply hd
    filter_upwards [hG, ae_restrict_mem measurableSet_Ioc] with s hg hmem
    refine ⟨hg.1, hF.continuous_integral_of_lowEnergy hs (h.smooth_rate s hmem.1) hT.le, ?_⟩
    intro u hu v hv
    refine (norm_add_le _ _).trans (add_le_add ?_ (derivativeRate_le hF hs hv.1 (hB s hmem)))
    rw [Real.norm_eq_abs]
    exact hg.2.1 u hu
  have heq : (fun s => frozenGeneratorRate F φ s s + derivativeRate F φ s s)
      =ᵐ[volume.restrict (Ioc 0 T)] movingTestRate F φ := by
    filter_upwards [hG,ae_restrict_mem measurableSet_Ioc] with s hg hmem
    have hi := integrable_mul_lowEnergy (hF.integrable hmem.1.le) (hs s hmem.1.le)
      (h.smooth_rate s hmem.1).continuous
    unfold frozenGeneratorRate derivativeRate movingTestRate
    rw [← integral_add hg.2.2 hi]
    simp only [add_mul, testTimeDerivative]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (hdiag.1.congr heq),?_⟩
  rw [intervalIntegral.integral_of_le hT.le, ← integral_congr_ae heq,hdiag.2]
  ring

/-- Time-dependent testing follows from the weak formulation, compact
energy support, and the differentiated test and generator estimates. -/
theorem admits (h : MovingTestData F φ K) (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N) :
    AdmitsMovingTest F φ := by
  constructor
  · intro T hT
    rcases hT.eq_or_lt with rfl | hp
    · exact IntervalIntegrable.refl
    · exact (h.positive_time hF hs hp).1
  · intro T hT
    rcases hT.eq_or_lt with rfl | hp
    · simp
    · exact (h.positive_time hF hs hp).2

end FengWangKac.MovingTestData
