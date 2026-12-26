import FengWangKac.SmoothPartition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A smooth angle on the space of macroscopic moments

A product of one-dimensional cutoffs separates the two concentric balls
of the maximum norm. No derivative of that norm is needed.
-/

noncomputable section

open Real Set Metric Filter
open scoped ContDiff

namespace FengWangKac

variable {δ : ℝ} {z : MacroMoments}

private def coordinateWindow (δ x : ℝ) :=
  smoothTransition (((3 * δ / 2) ^ 2 - x ^ 2) / (5 * δ ^ 2 / 4))

private theorem smooth_coordinateWindow (δ : ℝ) : ContDiff ℝ ∞ (coordinateWindow δ) :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- Angle on the centered moment coordinates. -/
def partitionAngle (δ : ℝ) (z : MacroMoments) :=
  π / 2 * (1 - ∏ i, coordinateWindow δ (z i))

theorem smooth_partitionAngle (δ : ℝ) : ContDiff ℝ ∞ (partitionAngle δ) := by
  have h (s : Finset MacroIndex) :
      ContDiff ℝ ∞ (fun z : MacroMoments => ∏ i ∈ s, coordinateWindow δ (z i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiff_const (𝕜 := ℝ) (n := ∞) (c := (1 : ℝ)) (E := MacroMoments))
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have he : ContDiff ℝ ∞ (fun z : MacroMoments => z i) := by fun_prop
      exact ((smooth_coordinateWindow δ).comp he).mul ih
  exact contDiff_const.mul (contDiff_const.sub (h Finset.univ))

theorem partitionAngle_range (δ : ℝ) (z : MacroMoments) :
    partitionAngle δ z ∈ Icc 0 (π / 2) := by
  have hp (i : MacroIndex) : 0 ≤ coordinateWindow δ (z i) := smoothTransition.nonneg _
  have hu (i : MacroIndex) : coordinateWindow δ (z i) ≤ 1 := smoothTransition.le_one _
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (Finset.prod_le_one
      (fun i _ => hp i) (fun i _ => hu i))),
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (Finset.prod_nonneg fun i _ => hp i))⟩

theorem partitionAngle_inner (hδ : 0 < δ) (hz : ‖z‖ ≤ δ) : partitionAngle δ z = 0 := by
  have h (i : MacroIndex) (_ : i ∈ Finset.univ) : coordinateWindow δ (z i) = 1 := by
    have hi : |z i| ≤ δ := (norm_le_pi_norm z i).trans hz
    have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hs
    apply smoothTransition.one_of_one_le
    exact (one_le_div (by positivity : 0 < 5 * δ ^ 2 / 4)).mpr (by linarith only [hs])
  rw [partitionAngle, Finset.prod_eq_one h, sub_self, mul_zero]

theorem partitionAngle_plateau (hδ : 0 < δ) (hz : 3 * δ / 2 ≤ ‖z‖) :
    partitionAngle δ z = π / 2 := by
  have hh := not_lt.mpr hz
  rw [pi_norm_lt_iff (by positivity : 0 < 3 * δ / 2), not_forall] at hh
  obtain ⟨i,hi⟩ := hh
  rw [Real.norm_eq_abs, not_lt] at hi
  have hs := pow_le_pow_left₀ (by positivity) hi 2
  rw [sq_abs] at hs
  have h : coordinateWindow δ (z i) = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
      (by positivity))
  rw [partitionAngle, Finset.prod_eq_zero (Finset.mem_univ i) h, sub_zero, mul_one]

theorem partitionAngle_outer (hδ : 0 < δ) (hz : 2 * δ ≤ ‖z‖) :
    partitionAngle δ z = π / 2 :=
  partitionAngle_plateau hδ (by linarith)

def goodWindow (δ : ℝ) (z : MacroMoments) := cos (partitionAngle δ z)
def badWindow (δ : ℝ) (z : MacroMoments) := sin (partitionAngle δ z)

theorem smooth_goodWindow (δ : ℝ) : ContDiff ℝ ∞ (goodWindow δ) := (smooth_partitionAngle δ).cos
theorem smooth_badWindow (δ : ℝ) : ContDiff ℝ ∞ (badWindow δ) := (smooth_partitionAngle δ).sin

theorem goodWindow_nonneg (δ : ℝ) (z : MacroMoments) : 0 ≤ goodWindow δ z :=
  cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (by positivity)).trans (partitionAngle_range δ z).1,
    (partitionAngle_range δ z).2⟩

theorem badWindow_nonneg (δ : ℝ) (z : MacroMoments) : 0 ≤ badWindow δ z :=
  sin_nonneg_of_mem_Icc ⟨(partitionAngle_range δ z).1,
    (partitionAngle_range δ z).2.trans (half_le_self pi_pos.le)⟩

theorem goodWindow_outer (hδ : 0 < δ) (hz : 2 * δ ≤ ‖z‖) : goodWindow δ z = 0 := by
  rw [goodWindow, partitionAngle_outer hδ hz, cos_pi_div_two]

theorem badWindow_inner (hδ : 0 < δ) (hz : ‖z‖ ≤ δ) : badWindow δ z = 0 := by
  rw [badWindow, partitionAngle_inner hδ hz, sin_zero]

/-- Both windows have bounded derivatives. Outside the larger ball each
function attains a global extremum. -/
theorem partitionWindow_derivatives (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z, ‖fderiv ℝ (goodWindow δ) z‖ ≤ D ∧
      ‖fderiv ℝ (badWindow δ) z‖ ≤ D := by
  have hk := isCompact_closedBall (0 : MacroMoments) (2 * δ)
  obtain ⟨A, ha⟩ := hk.exists_bound_of_continuousOn
    ((smooth_goodWindow δ).continuous_fderiv (by simp)).continuousOn
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn
    ((smooth_badWindow δ).continuous_fderiv (by simp)).continuousOn
  have hA := (norm_nonneg _).trans (ha 0 (mem_closedBall_self (by positivity)))
  have hB := (norm_nonneg _).trans (hb 0 (mem_closedBall_self (by positivity)))
  refine ⟨A + B, by positivity, ?_⟩
  intro z
  by_cases hz : z ∈ closedBall (0 : MacroMoments) (2 * δ)
  · exact ⟨(ha z hz).trans (le_add_of_nonneg_right hB),
      (hb z hz).trans (le_add_of_nonneg_left hA)⟩
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  have hm : IsLocalMin (goodWindow δ) z := Eventually.of_forall fun y =>
    (goodWindow_outer hδ hz.le).trans_le (goodWindow_nonneg δ y)
  have hx : IsLocalMax (badWindow δ) z := Eventually.of_forall fun y => by
    rw [badWindow, badWindow, partitionAngle_outer hδ hz.le, sin_pi_div_two]
    exact sin_le_one _
  rw [hm.fderiv_eq_zero, hx.fderiv_eq_zero, norm_zero]
  exact ⟨by positivity, by positivity⟩

end FengWangKac
