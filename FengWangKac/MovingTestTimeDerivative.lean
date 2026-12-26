import FengWangKac.MovingTestTimeData
import FengWangKac.FluxRewriteScore

/-!
# Moving spatial tests against a fixed density

The fundamental theorem of calculus applies to each fixed configuration,
even when differentiability is only available at positive times. Separate
continuity supplies joint measurability for Fubini's theorem. The uniform
derivative bound is needed only on the energy support.
-/

noncomputable section

open MeasureTheory Set

namespace FengWangKac.MovingTestData

variable {N : ℕ} {F φ : ℝ → Configuration N → ℝ} {K T B : ℝ}

/-- Expectation of the time derivative of the test at u against the law at s. -/
def derivativeRate (F φ : ℝ → Configuration N → ℝ) (s u : ℝ) :=
  ∫ V, testTimeDerivative φ u V * F s V

private theorem bound_on_support {f g : Configuration N → ℝ}
    (hs : Function.support f ⊆ lowEnergy K N)
    (hb : ∀ V ∈ lowEnergy K N, |g V| ≤ B) (V : Configuration N) :
    ‖g V * f V‖ ≤ B * ‖f V‖ := by
  by_cases hz : f V = 0
  · simp [hz]
  · rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb V (hs hz)) (norm_nonneg _)

/-- A probability density supported in the energy shell preserves the
uniform bound on the time derivative. -/
theorem derivativeRate_le (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    {s u : ℝ} (hs' : 0 ≤ s) (hb : ∀ V ∈ lowEnergy K N, |testTimeDerivative φ u V| ≤ B) :
    ‖derivativeRate F φ s u‖ ≤ B := by
  have he : (∫ V, B * ‖F s V‖) = B := by
    rw [integral_const_mul]
    have hnorm : (fun V => ‖F s V‖) =ᵐ[volume] F s := by
      filter_upwards [hF.nonneg s hs'] with V hV
      exact Real.norm_of_nonneg hV
    rw [integral_congr_ae hnorm,hF.mass s hs',mul_one]
  exact (norm_integral_le_of_norm_le ((hF.integrable hs').norm.const_mul B)
    (Filter.Eventually.of_forall (bound_on_support (hs s hs') hb))).trans he.le

private theorem integrable_derivative_prod (h : MovingTestData F φ K)
    {f : Configuration N → ℝ} (hi : Integrable f)
    (hs : Function.support f ⊆ lowEnergy K N)
    {a b : ℝ} (ha : 0 ≤ a)
    (hb : ∀ t ∈ Ioc a b, ∀ V ∈ lowEnergy K N, |testTimeDerivative φ t V| ≤ B) :
    Integrable (Function.uncurry (fun V t => testTimeDerivative φ t V * f V))
      (volume.prod (volume.restrict (Ioc a b))) := by
  classical
  let w := fun V : Configuration N =>
    (Ioc a b).piecewise (fun t => testTimeDerivative φ t V) (fun _ => 0)
  have hw : Measurable (Function.uncurry w) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro t
      by_cases ht : t ∈ Ioc a b
      · simpa only [w, piecewise_eq_of_mem _ _ _ ht] using
          (h.smooth_rate t (ha.trans_lt ht.1)).continuous
      · simp only [w, piecewise_eq_of_notMem _ _ _ ht]
        exact continuous_const
    · intro V
      exact ((h.continuous_rate V).mono (fun _ hx => ha.trans_lt hx.1)).measurable_piecewise
        continuousOn_const measurableSet_Ioc
  have htime : IntegrableOn (fun _ : ℝ => B) (Ioc a b) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hmem : ∀ᵐ p : Configuration N × ℝ ∂volume.prod (volume.restrict (Ioc a b)),
      p.2 ∈ Ioc a b := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  refine (hi.norm.mul_prod htime).mono' ?_ ?_
  · apply (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable.comp_fst).congr
    filter_upwards [hmem] with p hp
    simp [Function.uncurry,w,hp]
  · filter_upwards [hmem] with p hp
    rw [mul_comm]
    exact bound_on_support hs (hb p.2 hp) p.1

/-- The increment from varying the test alone against a fixed density.
In particular, the test need not be smooth at time zero. -/
theorem increment_test (h : MovingTestData F φ K)
    (hF : IsWeakKacSolution F)
    (hs : ∀ t, 0 ≤ t → Function.support (F t) ⊆ lowEnergy K N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hT : b ≤ T)
    (hb : ∀ t ∈ Ioc 0 T, ∀ V ∈ lowEnergy K N, |testTimeDerivative φ t V| ≤ B) :
    IntegrableOn (derivativeRate F φ a) (Ioc a b) ∧
    (∫ s in Ioc a b, derivativeRate F φ a s) =
      (∫ V, φ b V * F a V) - ∫ V, φ a V * F a V := by
  have hp := h.integrable_derivative_prod (hF.integrable ha) (hs a ha) ha
    (fun t ht => hb t ((Ioc_subset_Ioc ha hT) ht))
  have hi (s : ℝ) (hs' : 0 ≤ s) : Integrable (fun V => φ s V * F a V) := by
    apply integrable_mul_lowEnergy (hF.integrable ha) (hs a ha)
    rcases hs'.eq_or_lt with rfl | hpos
    · exact h.continuous_initial
    · exact (h.smooth s hpos).continuous
  refine ⟨hp.integral_prod_right,?_⟩
  unfold derivativeRate
  rw [← integral_integral_swap hp, ← integral_sub (hi b (ha.trans hab)) (hi a ha)]
  refine integral_congr_ae ?_
  filter_upwards [hp.prod_right_ae] with V hV
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (((h.continuous V).mono (fun _ hx => ha.trans hx.1)).mul continuousOn_const)
    (fun s hs' => (h.differentiable V s (ha.trans_lt hs'.1)).hasDerivAt.mul_const (F a V))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hV)

end FengWangKac.MovingTestData
