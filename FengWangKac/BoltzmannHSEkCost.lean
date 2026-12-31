import FengWangKac.BoltzmannHSEkProduct

/-! # Integrable angular variation from Fisher information and the cubic moment -/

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

def slope (f : Velocity → ℝ) (v : Velocity) := ‖fderiv ℝ f v‖

theorem slope_nonneg (f : Velocity → ℝ) (v : Velocity) : 0 ≤ slope f v := norm_nonneg _

theorem slope_continuous (hf : LogSlice f c C a A L) : Continuous (slope f) :=
  ((LongTime.slice_c1 hf).continuous_fderiv le_rfl).norm

theorem slope_expected (hf : LogSlice f c C a A L) (hi : information f ≤ I) :
    Expected volume (slope f) (1+I) := by
  have he : Expected volume (energyDensity (amplitude f)) (I/4) :=
    ⟨amplitude_energy_int hf, by unfold information at hi; linarith⟩
  have hm : Expected volume f 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  refine ((hm.add (he.scale (show 0 ≤ (4:ℝ) by norm_num))).trans
    (show 1+4*(I/4) ≤ 1+I by linarith)).mono (slope_continuous hf).measurable
    (slope_nonneg f) ?_
  intro v
  have hd : HasFDerivAt f (f v • fderiv ℝ (logDensity f) v) v := by
    have hh := (hf.logControl.diff v).hasFDerivAt.exp
    have hh' : (fun v => exp (logDensity f v)) = f :=
      funext fun v => Real.exp_log (hf.density.pos v)
    rwa [hh',congrFun hh' v] at hh
  rw [slope, hd.fderiv, norm_smul, Real.norm_of_nonneg (hf.density.pos v).le, amplitude_energy hf]
  have hv : ‖fderiv ℝ (logDensity f) v‖ ≤ 1 + ‖fderiv ℝ (logDensity f) v‖^2 :=
    by nlinarith [sq_nonneg (‖fderiv ℝ (logDensity f) v‖ - 1)]
  linarith only [mul_le_mul_of_nonneg_left hv (hf.density.pos v).le]

def kernel (γ B : ℝ) := Relaxation.radialCost ((γ-3)/2) B

theorem shifted_power (hγ : VerySoft γ) (z : Velocity) :
    ‖z‖^γ * ‖z‖ = (‖z‖^((γ-3)/2+2))^2 := by
  rcases (norm_nonneg z).eq_or_lt with h|h
  · rw [← h, zero_rpow (show (γ-3)/2+2 ≠ 0 by linarith [hγ.2])]
    simp
  rw [← Real.rpow_natCast,← Real.rpow_mul h.le,
    show ((γ-3)/2+2)*(↑(2:ℕ):ℝ) = γ+1 by push_cast; ring, Real.rpow_add h, Real.rpow_one]

theorem translated (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (v : Velocity) :
    Expected volume (fun w => (‖v-w‖^γ * ‖v-w‖) * f w) (kernel γ B) := by
  have hg : VerySoft ((γ-3)/2) := ⟨by linarith [hγ.1],by linarith [hγ.2]⟩
  simp_rw [shifted_power hγ]
  exact Relaxation.singular_mean hf.density hf.continuous.measurable hg hB v

theorem kernel_nonneg (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) : 0 ≤ kernel γ B := by
  apply le_trans _ (translated hf hγ hB 0).le
  exact integral_nonneg fun w => by have := hf.density.pos w; positivity

def cost (γ B I : ℝ) := kernel γ B * (1 + I)

theorem cost_nonneg (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) :
    0 ≤ cost γ B I :=
  mul_nonneg (kernel_nonneg hf hγ hB)
    ((integral_nonneg (slope_nonneg f)).trans (slope_expected hf hi).le)

def part (γ : ℝ) (f : Velocity → ℝ) (x : Pair) :=
  slope f x.1 * ((‖x.1-x.2‖^γ * ‖x.1-x.2‖) * f x.2)

theorem part_expected (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) :
    Expected (volume.prod volume) (part γ f) (cost γ B I) := by
  have hn := slope_continuous hf
  have hc := hf.continuous
  refine joint (by unfold part; fun_prop) (fun x => ?_)
    ((slope_expected hf hi).scale (kernel_nonneg hf hγ hB)) (ae_of_all _ fun v => ?_)
  · unfold part
    have := slope_nonneg f x.1
    have := hf.density.pos x.2
    positivity
  rw [mul_comm]
  exact (translated hf hγ hB v).scale (slope_nonneg f v)

end Fisher.Temporal
end FengWangKac.Boltzmann
