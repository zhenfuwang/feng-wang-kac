import FengWangKac.KacSampleRate
import FengWangKac.ItoBalanceCast

/-! # From the particle martingale identity to a spacetime evolution -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

theorem Sample.evolution [IsFiniteMeasure Q] (h : Sample W hn μ Q X)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Ito.RealEvolution Q h.filtration (fun t x => φ (X t x))
      (fun w => generator φ (X w.1 w.2)) := by
  intro s t hs hst H hm B hb
  have he := h.process.diffusion hs hst hm hb hc hk
  have hi := (h.drift_rate hc hk).integrable.interval hs hst
  have hj : Measurable H := hm.mono (h.filtration.le s) le_rfl
  have hw : Integrable (fun w => H w.2 * generator φ (X w.1 w.2)) (Ito.window Q s t) := hi.bdd_mul (hj.comp measurable_snd).aestronglyMeasurable
    ⟨B,fun w => (Real.norm_eq_abs _).trans_le (hb w.2)⟩
  rw [Ito.window_integral hst hw]
  simp only [mul_comm (H _)]
  exact sub_eq_iff_eq_add'.mpr he.eq

end FengWangKac.KacProcess
