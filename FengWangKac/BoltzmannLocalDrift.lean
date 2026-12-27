import FengWangKac.BoltzmannLocalPath
import FengWangKac.BoltzmannCutoffWeakTests

/-! # Identification and time integrability of the drift against bounded measurable tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Uniformization.Local
open JointEntropyPair Sharp Sharp.Rosenthal Sums

variable {n j : ℕ} {W : Rate} {a A c C B D d K L M R T r s t : ℝ}
variable {u : ℝ → Velocity → ℝ} {f g ψ : Velocity → ℝ} {v w : Velocity}
variable {P J : Pair → ℝ} {p : Pair} {μ ν : Measure Velocity}
variable {ρ : ℕ → Measure Velocity} {F : ℕ → Velocity → ℝ}
variable {H : Set Velocity} {S : Set Pair} {σ : Direction}

theorem drift_eq (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ B) :
    drift W ψ (velocityLaw f) = ∫ v, ψ v * Q W f f v := by
  have hp : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have hj : AEStronglyMeasurable (fun p : Pair => ψ p.1) volume :=
    (hm.comp measurable_fst).aestronglyMeasurable
  have ht (p : Pair) : ‖ψ p.1‖ ≤ B := hu _
  have hi := (hw.generator hp).bdd_mul hj ⟨B,ht⟩
  rw [drift,Packets.law_pair_integral hf.integrable hf.integrable (fun v => (hf.pos v).le)
    (fun v => (hf.pos v).le),← hw.symmetric hp hj ht]
  refine (integral_prod _ hi).trans ?_
  simp only [integral_const_mul,Q]

namespace Path

variable (h : Path W L f u T c C a A)
include h

theorem rate_int (hw : Clock W L) (ht : t ∈ Icc 0 T) :
    Integrable (Function.uncurry (fun r => Q W (u r) (u r)))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have ha := (h.curve.bounds t ht).decay
  have hi : Integrable (bell (collisionBound C a L) a) :=
    (gaussian_integrable_velocity ha).const_mul _
  refine (hi.comp_snd (volume.restrict (Ioc 0 t))).mono'
    (measurable_Q W h.curve.measurable).aestronglyMeasurable ?_
  have hh : ∀ᵐ z : ℝ × Velocity ∂(volume.restrict (Ioc 0 t)).prod volume, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩)
  filter_upwards [hh] with z hz
  exact (h.curve.bounds _ hz).collision_bell (h.curve.density _ hz) hw.bounded _

theorem tested (hw : Clock W L) (ht : t ∈ Icc 0 T)
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ B) :
    Integrable (fun z : ℝ × Velocity => ψ z.2 * Q W (u z.1) (u z.1) z.2)
      ((volume.restrict (Ioc 0 t)).prod volume) :=
  (h.rate_int hw ht).bdd_mul (hm.comp measurable_snd).aestronglyMeasurable ⟨B,fun z => hu z.2⟩

theorem derivative (hw : Clock W L) (ht : t ∈ Icc 0 T)
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ B) :
    HasDerivWithinAt (fun r => ∫ v, ψ v * u r v)
      (∫ v, ψ v * Q W (u t) (u t) v) (Icc 0 T) t := by
  have hf := h.curve.density _ (left_mem_Icc.mpr h.time.le)
  rw [h.initial] at hf
  haveI := velocityLaw_prob hf
  have hd := (trajectory_solves (μ := velocityLaw f) hw).weak ψ B hm hu t ht.1
  rw [← h.law t ht,drift_eq hw.bounded (h.curve.density t ht) hm hu] at hd
  have he : EqOn (fun r => ∫ v, ψ v * u r v)
      (fun r => meanTest (trajectory W L (velocityLaw f) r) ψ) (Icc 0 T) := by
    intro r hr
    dsimp only
    rw [← h.law _ hr,meanTest,velocityLaw_integral (h.curve.density r hr)]
  exact (hd.mono Icc_subset_Ici_self).congr he (he ht)

end Path

end Uniformization.Local

end FengWangKac.Boltzmann
