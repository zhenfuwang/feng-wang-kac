import FengWangKac.BoltzmannHSEkEnvelope

/-! # Cancellation of the kinetic weight in the rotated partner integral -/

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

def undo (γ : ℝ) (x : Spin) := |x.1|^(-γ)

theorem undo_meas (γ : ℝ) : Measurable (undo γ) := by unfold undo; fun_prop

theorem undo_nn (γ : ℝ) (x : Spin) : 0 ≤ undo γ x := by unfold undo; positivity

theorem baseline (h : Control g M) (hγ : VerySoft γ) (v : Velocity) (s : ℝ) :
    Expected (spinLaw γ) (fun x => undo γ x * g (v-spoke x s)) M := by
  have hg := h.meas
  have ht : Expected volume (fun z => g (v-z)) M :=
    ⟨(integrable_comp_sub_left g v).mpr h.avg.integrable,
      by rw [integral_sub_left_eq_self]; exact h.avg.le⟩
  have hp : Expected (powerLaw γ) (fun z => ‖z‖^(-γ) * g (v-z)) M := by
    rw [powerLaw_expected]
    refine ht.mono (by fun_prop) (fun z => by have := h.nn (v-z); positivity) (fun z => ?_)
    rcases (norm_nonneg z).eq_or_lt with he|he
    · rw [← he,Real.zero_rpow (show γ ≠ 0 by linarith [hγ.2]),zero_mul]
      exact h.nn _
    rw [← mul_assoc,← Real.rpow_add he,add_neg_cancel,Real.rpow_zero,one_mul]
  simpa only [spoke_norm,undo] using spinLaw_expected γ s (by fun_prop) hp

theorem gain_dilation (hs : |s| ≤ π/2) (hγ : VerySoft γ) :
    1/2 ≤ cos (s/2) ∧ gainFactor γ s ≤ 2 := by
  have ha := abs_le.mp hs
  have hn : 0 ≤ cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith,ha.2⟩
  have hh : 0 ≤ cos (s/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  have ht := Real.cos_two_mul (s/2)
  rw [mul_div_cancel₀ s (by norm_num : (2:ℝ) ≠ 0)] at ht
  have h : 1/2 ≤ cos (s/2) := by nlinarith
  have h' : 0 < cos (s/2) := by linarith
  refine ⟨h,le_trans ?_ ((inv_le_iff_one_le_mul₀ h').mpr (by linarith) :
      (cos (s/2))⁻¹ ≤ 2)⟩
  rw [gainFactor,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge h' (Real.cos_le_one _) (by linarith [hγ.2])

theorem undo_dilate (hγ : VerySoft γ) (hc : 1/2 ≤ c) {x y : Spin}
    (he : y.1 = c*x.1) : undo γ x ≤ 8 * undo γ y := by
  have hh : |x.1| ≤ 2*|y.1| := by
    rw [he,abs_mul,abs_of_pos (by linarith : 0 < c)]
    linarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg x.1)]
  refine (Real.rpow_le_rpow (abs_nonneg _) hh (by linarith [hγ.2] : 0 ≤ -γ)).trans ?_
  rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show -γ ≤ ((3:ℕ):ℝ) by push_cast; linarith [hγ.1])
  rw [Real.rpow_natCast] at h
  exact h.trans_eq (by norm_num)

theorem displaced (h : Control g M) (hγ : VerySoft γ) (hs : |s| ≤ π/2) (v : Velocity) :
    Expected (spinLaw γ) (fun x => undo γ x * g (partner v x - kick s x)) (8*(2*M)) := by
  obtain ⟨hc,hg⟩ := gain_dilation hs hγ
  have hp : 0 < cos (s/2) := by linarith
  have hn : 0 ≤ gainFactor γ s := Real.rpow_nonneg hp.le _
  obtain ⟨T,hT,ht,_,he⟩ := gain_transform hp γ
  let P (x : Spin) := undo γ x * g (partner v x)
  have hh : Expected (spinLaw γ) P M := baseline h hγ v 0
  have hu : Expected (spinLaw γ) (P ∘ T) (2*M) := by
    have hi := hh.integrable.smul_measure (c := ENNReal.ofReal (gainFactor γ s))
      ENNReal.ofReal_ne_top
    refine ⟨hT.integrable_comp_of_integrable hi, ?_⟩
    simp only [Function.comp_apply]
    rw [integral_preserving hT hi.aestronglyMeasurable,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_ofReal hn]
    exact (mul_le_mul_of_nonneg_left hh.le hn).trans (mul_le_mul_of_nonneg_right hg h.nonneg)
  refine (hu.scale (by norm_num : (0:ℝ) ≤ 8)).mono
    ((undo_meas γ).mul (h.meas.comp (show Continuous
      (fun x => partner v x - kick s x) by fun_prop).measurable))
    (fun x => mul_nonneg (undo_nn _ _) (h.nn _)) (fun x => ?_)
  simp only [Function.comp_apply,P,he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (undo_dilate hγ hc (ht x)) (h.nn _)

end Dual

end Fisher.Temporal
end FengWangKac.Boltzmann
