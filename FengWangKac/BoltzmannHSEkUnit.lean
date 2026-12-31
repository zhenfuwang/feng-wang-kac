import FengWangKac.BoltzmannHSEkPair

/-! # The near-diagonal cost and its velocity translations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

namespace Dual

def trigger (x : Spin) := if |x.1| < 1 then (1:ℝ) else 0

def localMass (γ : ℝ) := ∫ z, localPower γ z

theorem trigger_meas : Measurable trigger :=
  Measurable.ite (measurableSet_lt measurable_fst.abs measurable_const)
    measurable_const measurable_const

theorem trigger_nn (x : Spin) : 0 ≤ trigger x := by unfold trigger; split <;> simp

theorem local_average (hγ : VerySoft γ) : Expected (spinLaw γ) trigger (localMass γ) := by
  let H (z : Velocity) := if ‖z‖ < 1 then (1:ℝ) else 0
  have hm : Measurable H := Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    measurable_const measurable_const
  have hi : Expected (powerLaw γ) H (localMass γ) := by
    have he : (fun z : Velocity => ‖z‖^γ * H z) = localPower γ := by
      funext z
      simp only [H,localPower,indicator,mem_Iio]
      split <;> simp
    rw [powerLaw_expected,he]
    exact ⟨hγ.localPower_integrable,le_rfl⟩
  simpa only [trigger,H,spoke_norm] using spinLaw_expected γ 0 hm hi

theorem local_translation (hf : Control f M) (hγ : VerySoft γ)
    {P : Spin → Velocity} (hp : Continuous P) :
    Expected ((spinLaw γ).prod volume) (fun x => trigger x.1 * f (x.2 + P x.1))
      (M * localMass γ) := by
  have hm := (hf.meas.comp (continuous_snd.add (hp.comp continuous_fst)).measurable)
  refine joint ((trigger_meas.comp measurable_fst).mul hm)
    (fun p => mul_nonneg (trigger_nn _) (hf.nn _))
    ((local_average hγ).scale hf.nonneg) (ae_of_all _ fun x => ?_)
  have he : Expected volume (fun v => f (v + P x)) M :=
    ⟨hf.avg.integrable.comp_add_right _,by rw [integral_add_right_eq_self]; exact hf.avg.le⟩
  rw [mul_comm]
  exact he.scale (trigger_nn x)

theorem local_integral (hf : Control f M) (hg : Control g K) (hγ : VerySoft γ) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (fun x => trigger x.1 *
      (f (x.2+kick s x.1) + f (partner x.2 x.1 - kick s x.1) + g x.2))
      (M*localMass γ + M*localMass γ + K*localMass γ) := by
  have h₁ : Continuous (fun x => kick s x) := by fun_prop
  have h₂ : Continuous (fun x => -(spoke x 0)-kick s x) := by fun_prop
  have hh := ((local_translation hf hγ h₁).add (local_translation hf hγ h₂)).add
    (local_translation hg hγ (continuous_const (y := (0:Velocity))))
  have he (x : Spin) (v : Velocity) : v + (-spoke x 0-kick s x) = partner v x-kick s x := by
    unfold partner
    abel
  simpa only [he,add_zero,mul_add] using hh

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
