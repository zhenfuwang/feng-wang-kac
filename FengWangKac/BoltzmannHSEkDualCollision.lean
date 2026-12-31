import FengWangKac.BoltzmannHSEkDualArc

/-! # The collision operator tested against nonnegative functions of unit cubic norm -/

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

open Decay

theorem tested_drift (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hg : Admissible g) (hs : FoldAngle s) :
    Expected volume (fun v => |Decay.angularDrift γ f v s| * g v) (2*unitCost γ B I*s) := by
  have h₀ : |s| ≤ π/2 := by rw [abs_of_pos hs.1]; exact hs.2
  have h₁ := tested_variation hf hγ hB hi hg h₀
  have h₂ := tested_variation hf hγ hB hi hg (show |-s| ≤ π/2 by rwa [abs_neg])
  rw [abs_neg] at h₂
  have h := (h₁.add h₂).trans
    (show _ + _ ≤ 2*unitCost γ B I*s from le_of_eq (by rw [abs_of_pos hs.1]; ring))
  have hj : Expected volume (fun v => ∫ x,
      |spinChange f v s x| * g v + |spinChange f v (-s) x| * g v ∂spinLaw γ)
      (2*unitCost γ B I*s) :=
    ⟨h.integrable.integral_prod_right, (integral_prod_symm _ h.integrable).symm.trans_le h.le⟩
  have hm := (drift_measurable hf γ).comp
    (show Measurable (fun v : Velocity => (s,v)) from measurable_prodMk_left)
  refine hj.mono_ae (hm.abs.mul hg.meas)
    (ae_of_all _ fun v => mul_nonneg (abs_nonneg _) (hg.nn _)) ?_
  filter_upwards [h.integrable.prod_left_ae] with v hv
  conv_lhs =>
    rw [Decay.angularDrift,← abs_of_nonneg (hg.nn v),← abs_mul,← integral_mul_const,
      ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hv (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg.nn v)]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (hg.nn v)).trans_eq (add_mul _ _ _)

def cap (b : Angular) (γ B I : ℝ) := (1/2:ℝ) * (2*unitCost γ B I * ClassicalUpgrade.moment b)

theorem unitCost_nonneg (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I) (γ : ℝ) :
    0 ≤ unitCost γ B I := by
  have hM := (control hf hB hi).nonneg
  have hL : 0 ≤ localMass γ := integral_nonneg (localPower_nonneg _)
  unfold unitCost
  dsimp only
  positivity

theorem tested_collision (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : FirstMoment b) (hB : Expected volume (fun v => f v^3) B)
    (hi : information f ≤ I) (hg : Admissible g) :
    Expected volume (fun v => |softQ b γ f v| * g v) (cap b γ B I) := by
  have h₀ : Expected (angleMeasure b) (fun s => s) (ClassicalUpgrade.moment b) :=
    ⟨hb.first,le_rfl⟩
  have hm := h₀.scale (mul_nonneg zero_le_two (unitCost_nonneg hf hB hi γ))
  have h := joint ((drift_measurable hf γ).abs.mul (hg.meas.comp measurable_snd))
    (fun x => mul_nonneg (abs_nonneg _) (hg.nn _)) hm
    ((angleMeasure_range hb.folded).mono (fun _ hs => tested_drift hf hγ hB hi hg hs))
  have ht : Expected volume (fun v => ∫ s, |Decay.angularDrift γ f v s| * g v ∂angleMeasure b)
      (2*unitCost γ B I * ClassicalUpgrade.moment b) :=
    ⟨h.integrable.integral_prod_right, (integral_prod_symm _ h.integrable).symm.trans_le h.le⟩
  have hp := ht.scale (by norm_num : (0:ℝ) ≤ 1/2)
  have h₂ : Decay.Second (2*4) f (secondPrice C a L 8) := slice_second hf 8
  rw [← Decay.collision_self b γ hf.density]
  refine hp.mono ((Decay.collision_meas _ hf.continuous.measurable
    hf.continuous.measurable).abs.mul hg.meas) (fun _ => mul_nonneg (abs_nonneg _) (hg.nn _))
    (fun v => ?_)
  rw [(h₂.frame hb.folded hγ le_rfl v).2,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)) (hg.nn _)

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
