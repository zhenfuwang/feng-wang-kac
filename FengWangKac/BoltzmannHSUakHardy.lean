import FengWangKac.BoltzmannHSUajRegularity
import FengWangKac.BoltzmannHSLwkInitial
import FengWangKac.BoltzmannHSLwlHardy

/-! # Hardy control with the original and rotated partner -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

theorem fisher_positive (hf : LogSlice f c C a A L) : 0 ≤ information f := by
  rw [← fisherAt_integral hf]
  exact integral_nonneg (fisherAt_pos hf.density)

theorem hardy (hf : LogSlice f c C a A L) (hi : information f ≤ I) (v : Velocity) :
    Expected volume (fun w : Velocity => (‖w-v‖^2)⁻¹ * f w) I := by
  obtain ⟨hu,hv⟩ := ParticleFI.at_center (tensorDensity_integrable hf.density.integrable)
    (ae_of_all _ fun _ => tensorDensity_nonneg (fun v => (hf.density.pos v).le) _)
    (ParticleFI.tensor_bound hf 1) 0 v
  let E := MeasurableEquiv.funUnique (Fin 1) Velocity
  have hE : MeasurePreserving E volume volume := measurePreserving_funUnique _ _
  rw [Real.sq_sqrt (fisher_positive hf)] at hv
  refine ⟨(hE.integrable_comp_emb E.measurableEmbedding).mp ?_,?_⟩
  · simp only [tensorDensity,Fin.prod_univ_one] at hu
    exact hu
  · rw [← hE.integral_comp']
    simp only [tensorDensity,Fin.prod_univ_one] at hv
    exact hv.trans hi

theorem hardy_spin (hf : LogSlice f c C a A L) (hi : information f ≤ I) (v : Velocity) (s : ℝ) :
    Expected (spinLaw (-2)) (fun x => f (v-spoke x s)) I := by
  have h := hardy hf hi v
  have hj : Expected (powerLaw (-2)) (fun z => f (v-z)) I := by
    rw [powerLaw_expected]
    have he (z : Velocity) : ‖z‖^(-2:ℝ)*f (v-z) = (‖v-z-v‖^2)⁻¹ * f (v-z) := by
      rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two,show v-z-v = -z by abel,norm_neg]
    simp only [he]
    exact ⟨(integrable_comp_sub_left _ v).mpr h.integrable,
      (integral_sub_left_eq_self (fun w => (‖w-v‖^2)⁻¹ * f w) volume v).trans_le h.le⟩
  exact spinLaw_expected _ _ (hf.continuous.measurable.comp (measurable_const.sub measurable_id)) hj

theorem hardy_partner (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (v : Velocity) (hs : |s| ≤ π/2) :
    Expected (spinLaw (-2)) (fun x => f (partner v x - kick s x)) (2*I) := by
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  obtain ⟨hc,hg⟩ := gain_dilation hs h₂
  have hp : 0 < cos (s/2) := by linarith
  have hn : 0 ≤ gainFactor (-2) s := Real.rpow_nonneg hp.le _
  obtain ⟨T,hT,_,_,he⟩ := gain_transform hp (-2)
  let P (x : Spin) := f (partner v x)
  have hh : Expected (spinLaw (-2)) P I := hardy_spin hf hi v 0
  have hu : Expected (spinLaw (-2)) (P ∘ T) (2*I) := by
    have hj := hh.integrable.smul_measure (c := ENNReal.ofReal (gainFactor (-2) s))
      ENNReal.ofReal_ne_top
    refine ⟨hT.integrable_comp_of_integrable hj, ?_⟩
    simp only [Function.comp_apply]
    rw [integral_preserving hT hj.aestronglyMeasurable,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_ofReal hn]
    exact (mul_le_mul_of_nonneg_left hh.le hn).trans
      (mul_le_mul_of_nonneg_right hg ((fisher_positive hf).trans hi))
  simpa only [Function.comp_def,P,he] using hu

theorem hardy_incoming (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hg : Fisher.Temporal.Dual.Control g K) (hs : |s| ≤ π/2) :
    Expected ((spinLaw (-2)).prod volume) (fun p =>
      g p.2 * f (partner p.2 p.1 - kick s p.1)) (2*I*K) := by
  have hI := (fisher_positive hf).trans hi
  have hc : Continuous (fun p : Spin × Velocity => partner p.2 p.1 - kick s p.1) := by fun_prop
  exact matrix hg (P := fun p => f (partner p.2 p.1 - kick s p.1)) (by positivity)
    (hf.continuous.measurable.comp hc.measurable)
    (fun _ => (hf.density.pos _).le) (fun v => hardy_partner hf hi v hs)

theorem hardy_outgoing (hf : LogSlice f c C a A L) (hi : information f ≤ I)
    (hg : Fisher.Temporal.Dual.Control g K) (s : ℝ) :
    Expected ((spinLaw (-2)).prod volume) (fun p =>
      g (p.2 + kick s p.1) * f (partner p.2 p.1 - kick s p.1)) (I*K) := by
  let P (p : Spin × Velocity) := f (p.2-spoke p.1 s)
  have hc : Continuous (fun p : Spin × Velocity => p.2 - spoke p.1 s) := by fun_prop
  have hm : Measurable P := hf.continuous.measurable.comp hc.measurable
  have hn (p) : 0 ≤ P p := (hf.density.pos _).le
  have h := matrix hg ((fisher_positive hf).trans hi) hm hn (fun v => hardy_spin hf hi v s)
  have hh := rebase ((hg.meas.comp measurable_snd).mul hm)
    (fun p => mul_nonneg (hg.nn _) (hn _)) h s
  have he (v : Velocity) (x : Spin) : v+kick s x-spoke x s = partner v x-kick s x := by
    unfold partner kick
    module
  simpa only [P,he] using hh

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
