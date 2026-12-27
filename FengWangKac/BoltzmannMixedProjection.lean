import FengWangKac.BoltzmannMixedIntegral

/-! # The mixed term from one conditional marginal and the reference -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin n} {hf : PositiveDensity f} {a : Velocity → ℝ} {b : Pair → ℝ}
variable {W : Rate} {L C : ℝ}

def mixedGain (f a : Velocity → ℝ) (z : Event) :=
  a (before z).1 * outgoingMass f z

def mixedChange (f a : Velocity → ℝ) (z : Event) :=
  a (before z).1 * massChange f z

theorem projection_meas (hb : W.pair.Bounded L) (hf : PositiveDensity f) :
    AEMeasurable (projection W f) volume := by
  simp_rw [show projection W f = fun v => Q W f f v / f v from funext (projection_eq hf W)]
  exact (Q_integrable hb hf.integrable hf.integrable).aemeasurable.div hf.integrable.aemeasurable

namespace Profile

theorem single_test_ae (h : Profile F hf a b) (i : Fin n) {g : Velocity → ℝ}
    (hg : AEMeasurable g volume) :
    (Integrable (fun V => F V * g (V i)) ↔ Integrable (fun v => singleDensity f a v * g v)) ∧
    (∫ V, F V * g (V i)) = ∫ v, singleDensity f a v * g v := by
  have hh : (fun V => F V * g (V i)) =ᵐ[volume] (fun V => F V * hg.mk g (V i)) := by
    filter_upwards [(Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure Velocity))
      (i := i)).eventually hg.ae_eq_mk] with V hv using congrArg (F V * ·) hv
  have he : (fun v => singleDensity f a v * g v) =ᵐ[volume]
      (fun v => singleDensity f a v * hg.mk g v) :=
    hg.ae_eq_mk.mono fun v hv => congrArg (singleDensity f a v * ·) hv
  rw [integrable_congr hh,integrable_congr he,integral_congr_ae hh,integral_congr_ae he]
  exact h.single_test i hg.measurable_mk

theorem loss (h : Profile F hf a b) (hb : W.pair.Bounded L) :
    Integrable (fun z => a z.1.1 * incomingMass f z) W.pair.law := by
  apply (hb.source (f := product (singleDensity f a) f)
    (h.single_int.mul_prod hf.integrable)).congr
  filter_upwards with z
  simp only [incomingMass,before,product,singleDensity]
  ring

theorem projection_test (h : Profile F hf a b) (hb : W.pair.Bounded L) (i : Fin n) :
    (Integrable (mixedChange f a) W.pair.law ↔
      Integrable (fun V => F V * projection W f (V i))) ∧
    (Integrable (mixedChange f a) W.pair.law →
      (∫ z, mixedChange f a z ∂W.pair.law) = marginalMean F i (projection W f)) := by
  have hu : Integrable (massChange f) W.pair.law :=
    (outgoing_int hb hf).sub (incoming_int hb hf)
  have hn (z : Event) : 0 ≤ massChange f z + incomingMass f z := by
    rw [massChange,sub_add_cancel]
    exact (product_pos hf _).le
  have he := weighted_event hu (incoming_int hb hf) hn h.ma (h.loss hb)
  have hp (v : Velocity) : a v * velocityMean W (massChange f) v =
      singleDensity f a v * projection W f v := by
    rw [massChange_mean,← projection_product hf,singleDensity]
    ring
  simp only [hp] at he
  have ht := h.single_test_ae i (projection_meas hb hf)
  exact ⟨he.1.trans ht.1.symm,fun h₁ => (he.2 h₁).trans ht.2.symm⟩

theorem gain_iff (h : Profile F hf a b) (hb : W.pair.Bounded L) (i : Fin n) :
    Integrable (mixedGain f a) W.pair.law ↔
      Integrable (fun V => F V * projection W f (V i)) := by
  rw [← (h.projection_test hb i).1]
  have he : mixedGain f a = mixedChange f a + (fun z => a z.1.1 * incomingMass f z) := by
    funext z
    simp only [mixedGain,mixedChange,massChange,Pi.add_apply,before,mul_sub,sub_add_cancel]
  rw [he]
  exact ⟨fun hi => by simpa only [add_sub_cancel_right] using hi.sub (h.loss hb),
    fun hi => hi.add (h.loss hb)⟩

end Profile
end FengWangKac.Boltzmann
