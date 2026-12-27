import FengWangKac.BoltzmannLogPositive

/-! # The extended negative logarithmic jump and its finite domain -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal

namespace Jump

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : Jump μ} {u v : α → ℝ}

/-- The real logarithm misses jumps leaving the positive support. -/
def logLoss (J : Jump μ) (u v : α → ℝ) (z : α × Direction) : ℝ≥0∞ :=
  ENNReal.ofReal (-J.logFlux u v z) +
    {x | 0 < u x.1 ∧ ¬0 < u (J.target x)}.indicator (fun _ => ∞) z

def loss (J : Jump μ) (u v : α → ℝ) := ∫⁻ z, J.logLoss u v z ∂J.law

theorem measurable_loss (J : Jump μ) (hu : Integrable u μ) (hv : Integrable v μ) :
    AEMeasurable (J.logLoss u v) J.law := by
  have hs := nullMeasurableSet_lt aemeasurable_const
    (J.source_meas hu.1).aemeasurable (f := fun _ => (0:ℝ))
  have ht := nullMeasurableSet_lt aemeasurable_const
    (J.target_meas hu.1).aemeasurable (f := fun _ => (0:ℝ))
  exact (J.log_meas hu hv).neg.ennreal_ofReal.add
    (aemeasurable_const.indicator₀ (hs.inter ht.compl))

theorem support_of_loss (hu : Integrable u μ) (hv : Integrable v μ)
    (hi : J.loss u v ≠ ∞) :
    ∀ᵐ z ∂J.law, 0 < u z.1 → 0 < u (J.target z) := by
  filter_upwards [ae_lt_top' (J.measurable_loss hu hv) hi] with z hz
  intro h
  by_contra hn
  have hp : z ∈ {x | 0 < u x.1 ∧ ¬0 < u (J.target x)} := ⟨h,hn⟩
  rw [logLoss,indicator_of_mem hp] at hz
  simp at hz

theorem loss_eq (hs : ∀ᵐ z ∂J.law, 0 < u z.1 → 0 < u (J.target z)) :
    J.loss u v = ∫⁻ z, ENNReal.ofReal (-J.logFlux u v z) ∂J.law := by
  apply lintegral_congr_ae
  filter_upwards [hs] with z hz
  have hh : ¬(0 < u z.1 ∧ ¬0 < u (J.target z)) := fun h => h.2 (hz h.1)
  simp only [logLoss,Set.indicator,mem_setOf_eq,if_neg hh,add_zero]

theorem finite_log_of_loss (hu : Integrable u μ) (hv : Integrable v μ)
    (hp : Integrable (fun z => max 0 (J.logFlux u v z)) J.law)
    (hi : J.loss u v ≠ ∞) : Integrable (J.logFlux u v) J.law := by
  rw [loss_eq (support_of_loss hu hv hi)] at hi
  have hm := integrable_toReal_of_lintegral_ne_top (J.log_meas hu hv).neg.ennreal_ofReal hi
  apply (hp.sub hm).congr
  filter_upwards with z
  simp only [Pi.sub_apply,ENNReal.toReal_ofReal']
  grind

end Jump

theorem LogFinite.loss_ne_top {hi : i ≠ l} (hg : LogFinite W F f hi) :
    (W.particle hi).loss F (tensorDensity f) ≠ ∞ := by
  rw [Jump.loss_eq hg.support]
  exact hg.integrable.neg.lintegral_lt_top.ne

theorem TwoGaussians.finite_iff_loss (h : TwoGaussians f c C a A)
    (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hb : W.pair.Bounded L) (hi : i ≠ l) :
    LogFinite W F f hi ↔ (W.particle hi).loss F (tensorDensity f) ≠ ∞ := by
  have hu := hF.integrable_left
  have hv := tensorDensity_integrable (N := n) hf.integrable
  exact ⟨LogFinite.loss_ne_top,fun ht =>
    ⟨Jump.support_of_loss hu hv ht,Jump.finite_log_of_loss hu hv
      (h.positive_log_integrable hf hF hb hi) ht⟩⟩

end FengWangKac.Boltzmann
