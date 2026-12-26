import FengWangKac.ParticleDissipationLimit

/-!
# Two applications of Fatou's lemma for the collision cutoff

A nonnegative spatial cost has a finite integral in the limit whenever
the lower limit of the integrals is finite. Applied first in time and
then in space, this gives spatial integrability before a limit of real
Bochner integrals is asserted.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace FengWangKac.KacDiagonal

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {X : ℕ → E → ℝ} {Y : E → ℝ} {b : ℝ}

theorem fatou_bound (hi : ∀ n, Integrable (X n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] X n) :
    (∫⁻ s, liminf (fun n => ENNReal.ofReal (X n s)) atTop ∂μ) ≤
      liminf (fun n => ENNReal.ofReal (∫ s, X n s ∂μ)) atTop := by
  have h (n) := ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)
  simp_rw [h]
  exact lintegral_liminf_le' fun n => (hi n).aemeasurable.ennreal_ofReal

theorem ae_finite_liminf (hi : ∀ n, Integrable (X n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hl : Tendsto (fun n => ∫ s, X n s ∂μ) atTop (𝓝 b)) :
    ∀ᵐ s ∂μ, liminf (fun n => ENNReal.ofReal (X n s)) atTop < ∞ := by
  have hlt := (ENNReal.continuous_ofReal.tendsto _).comp hl
  apply ae_lt_top'
  · simp only [liminf_eq_iSup_iInf_of_nat]
    exact AEMeasurable.iSup fun _ => AEMeasurable.iInf fun n =>
      AEMeasurable.iInf fun _ => (hi n).aemeasurable.ennreal_ofReal
  · exact ne_of_lt ((fatou_bound hi hn).trans_lt
      (hlt.liminf_eq.trans_lt ENNReal.ofReal_lt_top))

theorem fatou_limit (hi : ∀ n, Integrable (X n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hl : ∀ᵐ s ∂μ, Tendsto (fun n => X n s) atTop (𝓝 (Y s)))
    (hb : liminf (fun n => ENNReal.ofReal (∫ s, X n s ∂μ)) atTop < ∞) :
    Integrable Y μ ∧ ENNReal.ofReal (∫ s, Y s ∂μ) ≤
      liminf (fun n => ENNReal.ofReal (∫ s, X n s ∂μ)) atTop := by
  have hp : 0 ≤ᵐ[μ] Y := by
    filter_upwards [hl,ae_all_iff.mpr hn] with s hs hs'
    exact ge_of_tendsto' hs hs'
  have he : (∫⁻ s, ENNReal.ofReal (Y s) ∂μ) ≤
      liminf (fun n => ENNReal.ofReal (∫ s, X n s ∂μ)) atTop := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (fatou_bound hi hn)
    filter_upwards [hl] with s hs
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hs).liminf_eq.symm
  have hy : Integrable Y μ := ⟨aestronglyMeasurable_of_tendsto_ae _
    (fun n => (hi n).aestronglyMeasurable) hl,
    (hasFiniteIntegral_iff_ofReal hp).mpr (he.trans_lt hb)⟩
  exact ⟨hy,(ofReal_integral_eq_lintegral_ofReal hy hp).trans_le he⟩

theorem time_limit (hi : ∀ n, Integrable (X n) μ) (hn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hl : ∀ᵐ s ∂μ, Tendsto (fun n => X n s) atTop (𝓝 (Y s)))
    (hb : Tendsto (fun n => ∫ s, X n s ∂μ) atTop (𝓝 b)) :
    Integrable Y μ ∧ (∫ s, Y s ∂μ) ≤ b := by
  have hlt := (ENNReal.continuous_ofReal.tendsto _).comp hb
  have hp := ge_of_tendsto' hb (fun n => integral_nonneg_of_ae (hn n))
  obtain ⟨hy,h⟩ := fatou_limit hi hn hl (hlt.liminf_eq.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hy,(ENNReal.ofReal_le_ofReal_iff hp).mp (h.trans_eq hlt.liminf_eq)⟩

end FengWangKac.KacDiagonal
