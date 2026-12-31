import FengWangKac.BoltzmannHSEkArc

/-! # An absolute bound on the collision drift at each angle -/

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

open Decay

theorem change_continuous (hf : LogSlice f c C a A L)
    {Y : Type*} [TopologicalSpace Y]
    {v : Y → Velocity} {s : Y → ℝ} {x : Y → Spin}
    (hv : Continuous v) (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun y => spinChange f (v y) (s y) (x y)) := by
  have hk := continuous_kick hs hx
  have hp := continuous_partner hv hx
  exact ((hf.continuous.comp (hv.add hk)).mul (hf.continuous.comp (hp.sub hk))).sub
    ((hf.continuous.comp hv).mul (hf.continuous.comp hp))

theorem variation (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (fun x => |spinChange f x.2 s x.1|)
      ((cost γ B I + cost γ B I)*|s|) := by
  have hj := interval (P := Function.uncurry (motion f)) (s := 0) (t := s)
    (motion_continuous hf).measurable (fun x => density_nonneg hf _ _)
    (fun r _ => motion_expected hf hγ hB hi r)
  rw [zero_sub,abs_neg] at hj
  exact hj.mono
    (change_continuous hf continuous_snd continuous_const continuous_fst).abs.measurable
    (fun x => abs_nonneg _) (fun x => change_le hf x.2 x.1 s)

theorem drift_measurable (hf : LogSlice f c C a A L) (γ : ℝ) :
    Measurable (fun x : ℝ × Velocity => Decay.angularDrift γ f x.2 x.1) := by
  have hv : Continuous (fun y : (ℝ × Velocity) × Spin => y.1.2) :=
    continuous_snd.comp continuous_fst
  have hs : Continuous (fun y : (ℝ × Velocity) × Spin => y.1.1) :=
    continuous_fst.comp continuous_fst
  have hm := (change_continuous hf hv hs continuous_snd).add
    (change_continuous hf hv hs.neg continuous_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := spinLaw γ)).measurable

theorem drift (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) (hs : 0 ≤ s) :
    Expected volume (fun v => |Decay.angularDrift γ f v s|) (4*cost γ B I*s) := by
  have h₁ := variation hf hγ hB hi s
  have h₂ := variation hf hγ hB hi (-s)
  rw [abs_neg] at h₂
  have h := (h₁.add h₂).trans
    (show _ + _ ≤ 4*cost γ B I*s from le_of_eq (by rw [abs_of_nonneg hs]; ring))
  have hj : Expected volume
      (fun v => ∫ x, |spinChange f v s x| + |spinChange f v (-s) x| ∂spinLaw γ)
      (4*cost γ B I*s) :=
    ⟨h.integrable.integral_prod_right, (integral_prod_symm _ h.integrable).symm.trans_le h.le⟩
  have hm := (drift_measurable hf γ).comp
    (show Measurable (fun v : Velocity => (s,v)) from measurable_prodMk_left)
  refine hj.mono_ae hm.abs (ae_of_all _ fun v => abs_nonneg _) ?_
  filter_upwards [h.integrable.prod_left_ae] with v hv
  rw [Decay.angularDrift, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hv (ae_of_all _ fun x =>
    (Real.norm_eq_abs _).trans_le (abs_add_le _ _))

end Fisher.Temporal
end FengWangKac.Boltzmann
