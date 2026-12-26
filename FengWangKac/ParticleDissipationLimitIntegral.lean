import FengWangKac.ParticleEntropyLimit

/-!
# Monotone limits with bounds on integrated costs

The time variable gives an almost-everywhere bound on the supremum of
the costs. In the spatial variable that bound establishes integrability
of the limiting function. The statements use arbitrary underlying measures
so that the exceptional sets in the two steps need not be chosen jointly.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace FengWangKac.ParticleDissipationLimit

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {X : ℕ → E → ℝ}

/-- Finite bounds on increasing integral costs force the pointwise supremum
to be finite almost everywhere. It suffices for the bounds to converge. -/
theorem ae_finite_sup {a : ℕ → ℝ} {b : ℝ}
    (hi : ∀ n, Integrable (X n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hm : ∀ᵐ s ∂μ, Monotone fun n => X n s)
    (ha : Tendsto a atTop (𝓝 b)) (hb : ∀ n, (∫ s, X n s ∂μ) ≤ a n) :
    ∀ᵐ s ∂μ, (⨆ n, ENNReal.ofReal (X n s)) < ⊤ := by
  have hm' : Monotone (fun n => ∫ s, X n s ∂μ) := by
    intro n m hnm
    exact integral_mono_ae (hi n) (hi m) (hm.mono fun _ hs => hs hnm)
  have hu (n : ℕ) : (∫ s, X n s ∂μ) ≤ b := by
    refine ge_of_tendsto ha ?_
    filter_upwards [eventually_ge_atTop n] with m hnm
    exact (hm' hnm).trans (hb m)
  have hmeas (n : ℕ) := (hi n).aemeasurable.ennreal_ofReal
  have hmE : ∀ᵐ s ∂μ, Monotone fun n => ENNReal.ofReal (X n s) := by
    filter_upwards [hm] with s hs n m hnm
    exact ENNReal.ofReal_le_ofReal (hs hnm)
  apply ae_lt_top' (AEMeasurable.iSup hmeas)
  rw [lintegral_iSup' hmeas hmE]
  apply ne_of_lt
  refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := b))
  intro n
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
  exact ENNReal.ofReal_le_ofReal (hu n)

/-- A bounded monotone sequence of spatial integrals controls the integral
of the limit, whose measurability is inherited from its approximants. -/
theorem integrable_of_finite_sup {Y : E → ℝ}
    (hi : ∀ n, Integrable (X n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hm : ∀ᵐ s ∂μ, Monotone fun n => X n s)
    (hl : ∀ᵐ s ∂μ, Tendsto (fun n => X n s) atTop (𝓝 (Y s)))
    (hb : (⨆ n, ENNReal.ofReal (∫ s, X n s ∂μ)) < ⊤) :
    Integrable Y μ := by
  have hnn : ∀ᵐ s ∂μ, ∀ n, 0 ≤ X n s := ae_all_iff.mpr hn
  have hy : 0 ≤ᵐ[μ] Y := by
    filter_upwards [hl, hnn] with s hs hs'
    exact ge_of_tendsto' hs hs'
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hi n).aestronglyMeasurable) hl, (hasFiniteIntegral_iff_ofReal hy).mpr ?_⟩
  have hlin : Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (X n s) ∂μ) atTop
      (𝓝 (∫⁻ s, ENNReal.ofReal (Y s) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (f := fun n s => ENNReal.ofReal (X n s)) (F := fun s => ENNReal.ofReal (Y s))
      (fun n => (hi n).aemeasurable.ennreal_ofReal) ?_ ?_
    · filter_upwards [hm] with s hs n m hnm
      exact ENNReal.ofReal_le_ofReal (hs hnm)
    · filter_upwards [hl] with s hs
      exact (ENNReal.continuous_ofReal.tendsto _).comp hs
  refine lt_of_le_of_lt (le_of_tendsto' hlin ?_) hb
  intro n
  simp only [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
  exact le_iSup (fun m => ENNReal.ofReal (∫ s, X m s ∂μ)) n

end FengWangKac.ParticleDissipationLimit
