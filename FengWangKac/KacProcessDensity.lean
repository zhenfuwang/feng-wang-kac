import FengWangKac.KacProcessPacket
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Ordered particle measures and their density representatives -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g h φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}

def density (μ : Measure (Configuration N)) (V : Configuration N) : ℝ :=
  (μ.rnDeriv volume V).toReal

theorem density_int (μ : Measure (Configuration N)) [IsFiniteMeasure μ] :
    Integrable (density μ) :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

theorem law_density [IsFiniteMeasure μ] (ha : μ ≪ volume) : law (density μ) = μ := by
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq _ _ ha)
  filter_upwards [Measure.rnDeriv_lt_top μ volume] with V hv using ENNReal.ofReal_toReal hv.ne

theorem density_mono [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) (ha : ν ≪ volume) :
    density μ ≤ᵐ[volume] density ν := by
  have ha' := (Measure.absolutelyContinuous_of_le h).trans ha
  refine ae_le_of_forall_setIntegral_le (density_int μ) (density_int ν) fun A _ _ => ?_
  unfold density
  rw [Measure.setIntegral_toReal_rnDeriv ha' A,Measure.setIntegral_toReal_rnDeriv ha A]
  exact ENNReal.toReal_mono (measure_ne_top ν A) (h A)

theorem Packet.density_eq (hf : Packet W f) : density (law f) =ᵐ[volume] f := by
  filter_upwards [Measure.rnDeriv_withDensity₀ volume hf.int.aemeasurable.ennreal_ofReal,
    hf.pos] with V hv hp
  exact (congrArg ENNReal.toReal hv).trans (ENNReal.toReal_ofReal hp)

theorem density_packet (h : μ ≤ W.law) : Packet W (density μ) := by
  letI := isFiniteMeasure_of_le _ h
  have hw : Packet W W.density := ⟨W.integrable,W.nonneg,EventuallyLE.rfl⟩
  exact ⟨density_int μ,ae_of_all _ fun _ => ENNReal.toReal_nonneg,
    (density_mono h W.law_ac).trans_eq hw.density_eq⟩

theorem law_congr (he : f =ᵐ[volume] g) : law f = law g :=
  withDensity_congr_ae (he.mono fun _ hv => congrArg ENNReal.ofReal hv)

theorem Packet.law_add (hf : Packet W f) (hg : Packet W g) :
    law (f+g) = law f + law g := by
  have h : ∀ᵐ V ∂volume, ENNReal.ofReal ((f+g) V) =
      ENNReal.ofReal (hf.int.aemeasurable.mk f V) + ENNReal.ofReal (g V) := by
    filter_upwards [hf.pos,hg.pos,hf.int.aemeasurable.ae_eq_mk] with V hp hq he
    rw [Pi.add_apply,ENNReal.ofReal_add hp hq,he]
  refine (withDensity_congr_ae h).trans ?_
  refine (withDensity_add_left hf.int.aemeasurable.measurable_mk.ennreal_ofReal
    (fun V => ENNReal.ofReal (g V))).trans ?_
  exact congrArg (· + law g) (law_congr hf.int.aemeasurable.ae_eq_mk.symm)

end FengWangKac.KacProcess
