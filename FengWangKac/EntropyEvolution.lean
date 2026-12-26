import FengWangKac.SpatialIntegrability

/-!
# Relative entropy evolution from two weak laws

The normalized absolute entropy inequality and the time-dependent weak
equation for the logarithmic product are separate inputs. This file proves
their combination, including the time integrability assertion, with the
relative dissipation and the explicit defect of Lemma 3.4.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {K : ℝ}

def absoluteEntropy (F : Configuration N → ℝ) := (∫ V, F V * log (F V)) / N

def referenceIntegral (f : Velocity → ℝ) (F : Configuration N → ℝ) :=
  (∫ V, logTensor f V * F V) / N

theorem entropy_decomposition {f : Velocity → ℝ} {F : Configuration N → ℝ}
    (hp : ∀ v, 0 < f v) (hc : Continuous f) (hF : Integrable F)
    (hs : Function.support F ⊆ lowEnergy K N)
    (hi : Integrable (entropyDensity F (tensorDensity f))) :
    normalizedEntropy F (tensorDensity f) = absoluteEntropy F - referenceIntegral f F := by
  have hlog : Continuous (logTensor (N := N) f) := by
    have hprod : Continuous (tensorDensity (N := N) f) := by
      unfold tensorDensity
      fun_prop
    exact hprod.log fun V => (tensorDensity_pos hp V).ne'
  have ht := integrable_mul_lowEnergy hF hs hlog
  have heq : (fun V => F V * log (F V)) =
      fun V => entropyDensity F (tensorDensity f) V + logTensor f V * F V := by
    funext V
    by_cases h : F V = 0
    · simp [h, entropyDensity]
    · rw [entropyDensity, log_div h (tensorDensity_pos hp V).ne', logTensor]
      ring
  unfold normalizedEntropy absoluteEntropy referenceIntegral
  rw [heq, integral_add hi ht]
  ring

/-- Relative score and regularity at one time. The integrability
requirements here refer to spatial integrals. -/
structure SpatialEntropyData (F : Configuration N → ℝ) (f : Velocity → ℝ)
    (P : Configuration N → Configuration N) : Prop where
  score : HasWeakRelativeScore F f P
  log_regular : ContDiff ℝ 1 (logGradient f)
  bounds : ∃ G H, FluxBounds f G H
  directed : ∀ i j : Fin N, i ≠ j → Integrable (fun V => directedDefect f (V i) (V j) * F V)
  absolute : Integrable (dissipationDensity F (absoluteScore f P))
  mean_regular : ContDiff ℝ 1 (meanFlux f)

theorem SpatialEntropyData.balance {f : Velocity → ℝ} {F : Configuration N → ℝ}
    {P : Configuration N → Configuration N} (h : SpatialEntropyData F f P)
    (hp : ∀ v, 0 < f v) (hF : Integrable F) (hs : Function.support F ⊆ lowEnergy K N) :
    -dissipation F P + integratedDefect f F =
      -dissipation F (absoluteScore f P) - ∫ V, logTestDensity f F V := by
  obtain ⟨_, _, hb⟩ := h.bounds
  obtain ⟨hr, hz⟩ := h.score.remainder_zero hs h.log_regular hb h.directed
  obtain ⟨hv, ht⟩ := spatial_integrability h.score hp hF hs hb h.mean_regular h.directed
  exact (dissipation_balance hp h.absolute ht hv hr hz).2

variable {F : ℝ → Configuration N → ℝ} {f : ℝ → Velocity → ℝ}
  {P : ℝ → Configuration N → Configuration N}

/-- The H-theorem for the particle law, with no comparison density. -/
structure AbsoluteEntropyLaw (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) : Prop where
  time_integrable : ∀ t, 0 ≤ t →
    IntervalIntegrable (fun r => dissipation (F r) (A r)) volume 0 t
  inequality : ∀ t, 0 ≤ t → absoluteEntropy (F t) ≤
    absoluteEntropy (F 0) - ∫ r in (0 : ℝ)..t, dissipation (F r) (A r)

/-- Weak test with log of the product law. The mean defect in the
integrand is the time derivative identified in ReferenceEvolution. -/
structure LogTensorTestLaw (F : ℝ → Configuration N → ℝ) (f : ℝ → Velocity → ℝ) : Prop where
  time_integrable : ∀ t, 0 ≤ t →
    IntervalIntegrable (fun r => ∫ V, logTestDensity (f r) (F r) V) volume 0 t
  equation : ∀ t, 0 ≤ t → referenceIntegral (f t) (F t) =
    referenceIntegral (f 0) (F 0) + ∫ r in (0 : ℝ)..t, ∫ V, logTestDensity (f r) (F r) V

/-- No differentiability of the relative entropy curve is needed. The
spatial hypotheses may hold only almost everywhere in positive time. -/
theorem weak_entropy_evolution (hF : IsWeakKacSolution F)
    (hs : ∀ t, Function.support (F t) ⊆ lowEnergy K N)
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v) (hc : ∀ t, 0 ≤ t → Continuous (f t))
    (hi : ∀ t, 0 ≤ t → Integrable (entropyDensity (F t) (tensorDensity (f t))))
    (ha : AbsoluteEntropyLaw F (fun t => absoluteScore (f t) (P t)))
    (hl : LogTensorTestLaw F f)
    (hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), SpatialEntropyData (F t) (f t) (P t))
    (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r => -dissipation (F r) (P r) + integratedDefect (f r) (F r))
      volume 0 t ∧
    normalizedEntropy (F t) (tensorDensity (f t)) ≤ normalizedEntropy (F 0) (tensorDensity (f 0)) +
      ∫ r in (0 : ℝ)..t, -dissipation (F r) (P r) + integratedDefect (f r) (F r) := by
  have he : (fun r => -dissipation (F r) (P r) + integratedDefect (f r) (F r)) =ᵐ[
      volume.restrict (uIoc 0 t)]
      (fun r => -dissipation (F r) (absoluteScore (f r) (P r)) -
        ∫ V, logTestDensity (f r) (F r) V) := by
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hb] with r hr h
    exact h.balance (hp r hr.1.le) (hF.integrable hr.1.le) (hs r)
  have ia := ha.time_integrable t ht
  have it := hl.time_integrable t ht
  have ineg : IntervalIntegrable (fun r => -dissipation (F r) (absoluteScore (f r) (P r)))
      volume 0 t := ia.neg
  refine ⟨(ia.neg.sub it).congr_ae he.symm, ?_⟩
  have hde (r : ℝ) (hr : 0 ≤ r) := entropy_decomposition (hp r hr) (hc r hr)
    (hF.integrable hr) (hs r) (hi r hr)
  rw [hde t ht, hde 0 le_rfl, hl.equation t ht, intervalIntegral.integral_congr_ae_restrict he,
    intervalIntegral.integral_sub ineg it, intervalIntegral.integral_neg]
  linarith only [ha.inequality t ht]

end FengWangKac
