import FengWangKac.KacRoundBasic

/-!
# A normalized gradient majorant

The derivative of the scalar cutoff is bounded on the fixed unit
interval. On the support of the kernel each particle speed is at most
the mollification radius. Together these facts cost one inverse radius
and a constant depending only on the dimension and the cutoff.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff

namespace FengWangKac

open KacRound

variable {N : ℕ} {n : ℕ} {V : Configuration N}

theorem roundMajor_plateau (hv : V ∈ tsupport (roundBump n)) :
    roundMajor n V = gain N (((n : ℝ) + 1) / 2) := by
  let a := (n : ℝ) + 1
  have he : a ^ 2 * (energy V - N) ≤ 1 := scaled_energy _ _ hv
  have hm : (a / 2) ^ 2 * (energy V - N) ∈ closedBall (0 : ℝ) profile.rIn := by
    rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (energy_ge_count V)))]
    change _ ≤ 1 / 2
    linarith only [he]
  rw [roundMajor,kernel,scaled,profile.one_of_mem_closedBall hm,mul_one]

private theorem roundDerivative_bound {L : ℝ} (hL : 0 < L)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv profile x‖ ≤ L)
    (hv : V ∈ tsupport (roundBump n)) (i : Fin N) :
    ‖roundDerivative n V • V i‖ ≤ 2 * L * ((n : ℝ) + 1) * gain N ((n : ℝ) + 1) := by
  let a := (n : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have hc := gain_pos N ha
  have he : a ^ 2 * (energy V - N) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (energy_ge_count V)),scaled_energy _ _ hv⟩
  have hi : ‖V i‖ ≤ 1 / a := (norm_le_pi_norm V i).trans
    (by simpa only [mem_closedBall,dist_zero_right] using roundBump_tsupport n hv)
  rw [norm_smul]
  refine (mul_le_mul (b := 2 * (gain N a * (L * a ^ 2))) ?_ hi (norm_nonneg _)
    (by positivity)).trans_eq ?_
  · change ‖2 * (gain N a * (deriv profile (a ^ 2 * (energy V - N)) * a ^ 2))‖ ≤ _
    rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg zero_le_two,Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact h _ he
  · change _ = 2 * L * a * gain N a
    field_simp

/-- A scale-independent constant controls the gradient in every particle
variable by an inverse radius times a radial probability density. -/
theorem roundBump_gradient_bound (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ n (V : Configuration N) i,
      ‖particleGradient (roundBump n) i V‖ ≤ C * ((n : ℝ) + 1) * roundMajor n V := by
  have hc : ContDiff ℝ ∞ profile := profile.contDiff
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv (by simp)).continuousOn
  let L := |B| + 1
  have hL : 0 < L := by unfold L; positivity
  let d := Module.finrank ℝ (Configuration N)
  let C := 2 * L * 2 ^ d
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun n V i => ?_⟩
  by_cases hv : V ∈ tsupport (roundBump n)
  · rw [particleGradient_roundBump,roundMajor_plateau hv]
    refine (roundDerivative_bound hL (fun x hx => (hB x hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) hv i).trans_eq ?_
    unfold C d gain
    rw [div_pow]
    field_simp
  · rw [particleGradient_zero_outside hv,norm_zero]
    exact mul_nonneg (by positivity) (roundMajor_nonneg _ _)

end FengWangKac
