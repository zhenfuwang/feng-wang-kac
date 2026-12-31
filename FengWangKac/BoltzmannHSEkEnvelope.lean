import FengWangKac.BoltzmannHSEkScalar

/-! # Encoding first derivatives by an integrable majorant -/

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

def major (f : Velocity → ℝ) (v : Velocity) :=
  f v + f v^3 + slope f v + 4*energyDensity (amplitude f) v

structure Control (g : Velocity → ℝ) (M : ℝ) : Prop where
  meas : Measurable g
  nn : ∀ v, 0 ≤ g v
  avg : Expected volume g M

theorem Control.nonneg (h : Control g M) : 0 ≤ M :=
  (integral_nonneg h.nn).trans h.avg.le

theorem major_bound (_hf : LogSlice f c C a A L) (v : Velocity) :
    f v + f v^3 + slope f v ≤ major f v :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

def budget (B I : ℝ) := 1 + B + (1 + I) + I

theorem control (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) :
    Control (major f) (budget B I) := by
  have hc := hf.continuous
  have hm : Expected volume f 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  have he : Expected volume (fun v => 4*energyDensity (amplitude f) v) I :=
    ⟨(amplitude_energy_int hf).const_mul _,by rw [integral_const_mul]; exact hi⟩
  have hs := slope_continuous hf
  have hE : Continuous (energyDensity (amplitude f)) :=
    ((amplitude_c1 hf).continuous_fderiv le_rfl).norm.pow _
  refine ⟨by unfold major; fun_prop,fun v => ?_,((hm.add hB).add (slope_expected hf hi)).add he⟩
  exact le_trans (by have := slope_nonneg f v; have := hf.density.pos v; positivity)
    (major_bound hf v)

theorem major_cube (hf : LogSlice f c C a A L) (v : Velocity) :
    slope f v ^ 3 ≤ major f v ^ 2 := by
  have hd : HasFDerivAt f (f v • fderiv ℝ (logDensity f) v) v := by
    have hh := (hf.logControl.diff v).hasFDerivAt.exp
    have hh' : (fun v => exp (logDensity f v)) = f :=
      funext fun v => Real.exp_log (hf.density.pos v)
    rwa [hh',congrFun hh' v] at hh
  let x := ‖fderiv ℝ (logDensity f) v‖
  have hx : 0 ≤ x := norm_nonneg _
  have hp := hf.density.pos v
  have hs : slope f v = f v*x := by
    rw [slope,hd.fderiv,norm_smul,Real.norm_of_nonneg hp.le]
  have h₁ : f v^3 ≤ major f v :=
    (show f v^3 ≤ f v+f v^3+slope f v from by linarith [slope_nonneg f v]).trans
      (major_bound hf v)
  have h₂ : f v*x^2 ≤ major f v := by
    rw [major,amplitude_energy hf]
    change f v * x^2 ≤ f v + f v^3 + slope f v + 4*(f v*x^2/4)
    linarith [slope_nonneg f v,pow_nonneg hp.le 3]
  rw [hs,sq]
  rcases le_total x (f v) with h|h
  · have ht := mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ f v^3).trans h₁)
    linarith only [ht,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ f v^3*x^2)]
  have ht := mul_le_mul h₂ h₂ (by positivity) ((by positivity : 0 ≤ f v*x^2).trans h₂)
  linarith only [ht,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ f v^2*x^3)]

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
