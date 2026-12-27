import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A two-displacement Taylor estimate in a normed space -/

noncomputable section
open Real Metric

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → ℝ} {C : ℝ}

structure TestBound (G : E → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ContDiff ℝ 2 G
  value : ∀ x, ‖G x‖ ≤ C
  first : ∀ x, ‖fderiv ℝ G x‖ ≤ C
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C

theorem test_bound (hd : ContDiff ℝ 2 G) (hc : HasCompactSupport G) :
    ∃ C, TestBound G C := by
  have hd' := hd.fderiv_right (m := 1) (by norm_num)
  obtain ⟨A,ha⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨B,hb⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd'.continuous
  obtain ⟨D,hd₂⟩ := ((hc.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    (hd'.continuous_fderiv le_rfl)
  refine ⟨max A (max B D),?_,hd,fun x => (ha x).trans (le_max_left _ _),
    fun x => (hb x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x => (hd₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  exact (norm_nonneg _).trans ((ha 0).trans (le_max_left _ _))

theorem TestBound.remainder (hg : TestBound G C) (x y : E) :
    |G (x+y) - G x - fderiv ℝ G x y| ≤ C * ‖y‖^2 := by
  have hd := (hg.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hb (z : E) (hz : z ∈ closedBall x ‖y‖) :
      ‖fderiv ℝ G z - fderiv ℝ G x‖ ≤ C * ‖y‖ := by
    have h := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd w) (fun w _ => hg.second w) (Set.mem_univ x) (Set.mem_univ z)
    have he : ‖z-x‖ ≤ ‖y‖ := by rw [← dist_eq_norm]; exact mem_closedBall.mp hz
    exact h.trans (mul_le_mul_of_nonneg_left he hg.nonneg)
  have ht := (convex_closedBall x ‖y‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hg.smooth.differentiable (by norm_num) z) hb (mem_closedBall_self (norm_nonneg _))
    (by simp [mem_closedBall,dist_eq_norm] : x+y ∈ closedBall x ‖y‖)
  rw [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at ht
  exact ht

theorem TestBound.two_shifts (hg : TestBound G C) (x y z : E) :
    |G (x+y) - G x + (G (x+z) - G x)| ≤ C * (‖y+z‖ + ‖y‖^2 + ‖z‖^2) := by
  have hl := ((fderiv ℝ G x).le_opNorm (y+z)).trans
    (mul_le_mul_of_nonneg_right (hg.first x) (norm_nonneg _))
  rw [map_add,Real.norm_eq_abs] at hl
  have hy := abs_le.mp (hg.remainder x y)
  have hz := abs_le.mp (hg.remainder x z)
  have he := abs_le.mp hl
  apply abs_le.mpr
  constructor <;> linarith only [hy.1,hy.2,hz.1,hz.2,he.1,he.2]

end FengWangKac.Boltzmann
