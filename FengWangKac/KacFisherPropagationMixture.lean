import FengWangKac.KacFisherPropagationTotal

/-!
# Finite mixtures of positive densities

Testing each directional Fisher cost against the score of the mixture
gives convexity without selecting weak representatives. The weights
are uniform over a finite set of collision choices.
-/

noncomputable section
open MeasureTheory Real Finset InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {ι : Type*} [Fintype ι]
  {F W : Configuration N → ℝ} {U : ι → Configuration N → ℝ}

def mix (U : ι → Configuration N → ℝ) (V : Configuration N) :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ a, U a V

theorem mix_smooth (hu : ∀ a, ContDiff ℝ ∞ (U a)) : ContDiff ℝ ∞ (mix U) :=
  contDiff_const.mul (ContDiff.sum fun a _ => hu a)

theorem mix_bounds [Nonempty ι] {V : Configuration N} {a b : ℝ}
    (h : ∀ k, a ≤ U k V ∧ U k V ≤ b) : a ≤ mix U V ∧ mix U V ≤ b := by
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  unfold mix
  rw [le_inv_mul_iff₀ hn,inv_mul_le_iff₀ hn]
  constructor
  · simpa using sum_le_sum (s := univ) (fun k _ => (h k).1)
  · simpa using sum_le_sum (s := univ) (fun k _ => (h k).2)

theorem mix_pos [Nonempty ι] (hp : ∀ a V, 0 < U a V) (V : Configuration N) : 0 < mix U V :=
  mul_pos (by positivity) (sum_pos (fun a _ => hp a V) univ_nonempty)

private def tangentCost (D : Direction N) (P : Velocity) (F : Configuration N → ℝ)
    (V : Configuration N) :=
  2 * fderiv ℝ F V (D P) - ‖P‖^2 * F V

private theorem cost_gap (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) (D : Direction N)
    (P : Velocity) (V : Configuration N) :
    cost D F V - tangentCost D P F V =
      ‖projectGradient D (log ∘ F) V - P‖^2 * F V := by
  have he : F V * ⟪projectGradient D (log ∘ F) V,P⟫_ℝ = fderiv ℝ F V (D P) := by
    rw [projectGradient,toDual_symm_apply,ContinuousLinearMap.comp_apply]
    change F V * fderiv ℝ (fun W => log (F W)) V (D P) = _
    rw [fderiv.log (hf.differentiable (by simp) V) (hp V).ne',
      ContinuousLinearMap.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (hp V).ne']
  rw [cost,tangentCost,← he,norm_sub_sq_real]
  ring

private theorem tangent_mix (hu : ∀ a, ContDiff ℝ ∞ (U a)) (D : Direction N)
    (P : Velocity) (V : Configuration N) :
    tangentCost D P (mix U) V = mix (fun a => tangentCost D P (U a)) V := by
  have hd (a) := (hu a).differentiable (by simp) V
  have h : DifferentiableAt ℝ (fun W => ∑ a, U a W) V :=
    DifferentiableAt.fun_sum fun a _ => hd a
  unfold tangentCost mix
  rw [fderiv_const_mul h,fderiv_fun_sum (fun a _ => hd a)]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,
    sum_sub_distrib,← mul_sum]
  ring

theorem cost_mix [Nonempty ι] (hu : ∀ a, ContDiff ℝ ∞ (U a)) (hp : ∀ a V, 0 < U a V)
    (D : Direction N) (V : Configuration N) :
    cost D (mix U) V ≤ mix (fun a => cost D (U a)) V := by
  let P := projectGradient D (log ∘ mix U) V
  have he : cost D (mix U) V - tangentCost D P (mix U) V = 0 := by
    rw [cost_gap (mix_smooth hu) (mix_pos hp)]
    simp [P]
  rw [sub_eq_zero.mp he,tangent_mix hu]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by positivity)
  rw [← sub_nonneg,cost_gap (hu a) (hp a)]
  exact mul_nonneg (sq_nonneg _) (hp a V).le

theorem totalCost_mix [Nonempty ι] (hu : ∀ a, ContDiff ℝ ∞ (U a)) (hp : ∀ a V, 0 < U a V)
    (V : Configuration N) : totalCost (mix U) V ≤ mix (fun a => totalCost (U a)) V := by
  refine (sum_le_sum (s := univ) fun k _ => cost_mix hu hp (injectionAt k) V).trans_eq ?_
  simp only [mix,totalCost,← mul_sum]
  rw [sum_comm]

theorem average_mix (hw : Continuous W) (hk : HasCompactSupport W)
    (hu : ∀ a, Continuous (U a)) :
    average W (mix U) = (Fintype.card ι : ℝ)⁻¹ * ∑ a, average W (U a) := by
  have hi (a) : Integrable (fun V => W V * U a V) :=
    (hw.mul (hu a)).integrable_of_hasCompactSupport hk.mul_right
  unfold average mix
  rw [← integral_finset_sum _ (fun a _ => hi a),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun V => by dsimp only; rw [← mul_sum,mul_left_comm])

theorem average_cost_mix [Nonempty ι] (hw : Continuous W) (hk : HasCompactSupport W)
    (hn : ∀ V, 0 ≤ W V) (hu : ∀ a, ContDiff ℝ ∞ (U a)) (hp : ∀ a V, 0 < U a V)
    {B : ℝ} (hb : ∀ a, average W (totalCost (U a)) ≤ B) :
    average W (totalCost (mix U)) ≤ B := by
  have hi := (hw.mul (totalCost_continuous (mix_smooth hu) (mix_pos hp))).integrable_of_hasCompactSupport
    (μ := volume) hk.mul_right
  have hc (a) := totalCost_continuous (hu a) (hp a)
  have hj : Continuous (mix (fun a => totalCost (U a))) :=
    continuous_const.mul (continuous_finset_sum _ fun a _ => hc a)
  refine le_trans (b := average W (mix (fun a => totalCost (U a)))) ?_ ?_
  · exact integral_mono hi ((hw.mul hj).integrable_of_hasCompactSupport hk.mul_right)
      fun V => mul_le_mul_of_nonneg_left (totalCost_mix hu hp V) (hn V)
  · rw [average_mix hw hk hc,inv_mul_le_iff₀ (by positivity)]
    simpa using sum_le_sum (s := univ) fun a _ => hb a

end FengWangKac.KacFisherPropagation
