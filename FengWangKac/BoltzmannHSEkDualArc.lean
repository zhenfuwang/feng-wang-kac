import FengWangKac.BoltzmannHSEkUnit

/-! # Integrating the spherical derivative against an arbitrary dual cubic test -/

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

structure Admissible (g : Velocity → ℝ) : Prop where
  meas : Measurable g
  nn : ∀ v, 0 ≤ g v
  cube : Expected volume (fun v => g v^3) 1

theorem Admissible.ctl (hg : Admissible g) : Control (fun v => g v^3) 1 :=
  ⟨hg.meas.pow_const _,fun v => pow_nonneg (hg.nn v) _,hg.cube⟩

def unitCost (γ B I : ℝ) :=
  let M := budget B I
  3*((M*localMass γ + M*localMass γ + 1*localMass γ) + (M*M+8*(2*M)*1))

theorem motion_formula (f : Velocity → ℝ) (s : ℝ) (x : Spin) (v : Velocity) :
    motion f s (x,v) = |x.1| *
      (slope f (v+kick s x) * f (partner v x - kick s x) +
        slope f (partner v x - kick s x) * f (v+kick s x)) := by
  have he : spoke x s + (partner v x-kick s x) = v + kick s x := by
    unfold partner kick
    module
  simp only [motion,density,spoke_norm,he]

theorem tested_motion (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw γ).prod volume) (fun p => motion f s p * g p.2)
      (unitCost γ B I) := by
  have hh := control hf hB hi
  have hh₁ := local_integral hh hg.ctl hγ s
  have hh₂ := (outgoing hh hγ s).add (incoming hh hg.ctl hγ hs)
  have hc := (motion_continuous hf).measurable.comp
    (show Measurable (fun p : Spin × Velocity => (s,p)) from measurable_prodMk_left)
  change Measurable (motion f s) at hc
  refine ((hh₁.add hh₂).scale (by norm_num : (0:ℝ) ≤ 3)).mono
    (hc.mul (hg.meas.comp measurable_snd))
    (fun p => mul_nonneg (density_nonneg hf _ _) (hg.nn _)) ?_
  rintro ⟨x,v⟩
  let y := v + kick s x
  let z := partner v x - kick s x
  have hp := scalar hγ (abs_nonneg x.1) (hf.density.pos y).le (hf.density.pos z).le
    (slope_nonneg f y) (slope_nonneg f z) (hg.nn v) (major_bound hf y) (major_bound hf z)
    (major_cube hf y) (major_cube hf z)
  rw [motion_formula]
  refine hp.trans_eq ?_
  simp only [y,z,trigger,undo]
  ring

theorem tested_variation (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Admissible g) (hs : |s| ≤ π/2) :
    Expected ((spinLaw γ).prod volume) (fun x => |Decay.spinChange f x.2 s x.1| * g x.2)
      (unitCost γ B I * |s|) := by
  have hr : ∀ t ∈ uIcc 0 s, |t| ≤ π/2 := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    have hh : uIcc 0 s ⊆ Icc (-(π/2)) (π/2) :=
      uIcc_subset_Icc ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ ⟨h₁,h₂⟩
    exact abs_le.mpr (hh ht)
  have hj := interval (P := fun x : ℝ × Spin × Velocity => motion f x.1 x.2 * g x.2.2)
    (s := 0) (t := s)
    ((motion_continuous hf).measurable.mul (hg.meas.comp measurable_snd.snd))
    (fun x => mul_nonneg (density_nonneg hf _ _) (hg.nn _))
    (fun r ht => tested_motion hf hγ hB hi hg (hr r ht))
  rw [zero_sub,abs_neg] at hj
  refine hj.mono
    ((change_continuous hf continuous_snd continuous_const continuous_fst).abs.measurable.mul
      (hg.meas.comp measurable_snd)) (fun x => mul_nonneg (abs_nonneg _) (hg.nn _)) ?_
  intro x
  dsimp only
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (change_le hf x.2 x.1 s) (hg.nn _)

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
