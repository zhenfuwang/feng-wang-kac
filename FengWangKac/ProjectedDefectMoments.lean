import FengWangKac.ProjectedDefectWeight
import FengWangKac.FluxSmall

/-!
# Empirical data for the affine modes

The mass, weighted momentum and scalar second moment, together with the
averaged flux and its radial component, form a fixed finite-dimensional
space. Differentiation in a particle variable gives one factor of 1/N.
-/

noncomputable section
open Finset
open scoped InnerProductSpace

namespace FengWangKac
namespace ProjectedDefect

abbrev Data := ℝ × Velocity × ℝ × Velocity × ℝ

def sample (J : Velocity → Velocity) (v : Velocity) : Data :=
  (weight v, weight v • v, weight v * ‖v‖ ^ 2, J v, ⟪v, J v⟫_ℝ)

variable {N : ℕ} {J : Velocity → Velocity} {B : ℝ}

def average (J : Velocity → Velocity) (V : Configuration N) : Data :=
  (N : ℝ)⁻¹ • ∑ i, sample J (V i)

/-- Paired first-order bounds supplied by Lemma 4.6. -/
structure BoundedField (J : Velocity → Velocity) (B : ℝ) : Prop where
  large : 5 ≤ B
  smooth : ContDiff ℝ 1 J
  values : ∀ v, ‖J v‖ + |⟪v, J v⟫_ℝ| ≤ B
  derivatives : ∀ v, ‖fderiv ℝ J v‖ + ‖gradient (fun w => ⟪w,J w⟫_ℝ) v‖ ≤ B * bracket v

theorem BoundedField.sample_le (h : BoundedField J B) (v : Velocity) : ‖sample J v‖ ≤ B := by
  have hb : 1 ≤ B := by linarith [h.large]
  obtain ⟨h₁,h₂,h₃⟩ := weight_moments v
  simp only [sample, Prod.norm_def, norm_smul, max_le_iff, Real.norm_of_nonneg (weight_pos v).le,
    Real.norm_of_nonneg (mul_nonneg (weight_pos v).le (sq_nonneg _))]
  exact ⟨h₁.trans hb, h₂.trans hb, h₃.trans hb,
    (le_add_of_nonneg_right (abs_nonneg _)).trans (h.values v),
    (le_add_of_nonneg_left (norm_nonneg _)).trans (h.values v)⟩

theorem BoundedField.average_le (h : BoundedField J B) (V : Configuration N) :
    ‖average J V‖ ≤ B := by
  have hb : 0 ≤ B := by linarith [h.large]
  rw [average, norm_smul, norm_inv, Real.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => h.sample_le (V i))) (by positivity)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left hb inv_mul_le_one

private theorem pair_bound {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {u : Velocity → E} {w : Velocity → E'}
    {v : Velocity} (hu : DifferentiableAt ℝ u v) (hw : DifferentiableAt ℝ w v)
    (bu : ‖fderiv ℝ u v‖ ≤ B) (bw : ‖fderiv ℝ w v‖ ≤ B) :
    ‖fderiv ℝ (fun x => (u x, w x)) v‖ ≤ B := by
  rw [(hu.hasFDerivAt.prodMk hw.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans bu) ?_
  intro x
  rw [Prod.norm_def, max_le_iff]
  exact ⟨((fderiv ℝ u v).le_opNorm x).trans (mul_le_mul_of_nonneg_right bu (norm_nonneg _)),
    ((fderiv ℝ w v).le_opNorm x).trans (mul_le_mul_of_nonneg_right bw (norm_nonneg _))⟩

theorem BoundedField.sample_diff (h : BoundedField J B) : Differentiable ℝ (sample J) := by
  have hw := contDiff_weight.differentiable le_rfl
  have hj := h.smooth.differentiable le_rfl
  have hr : Differentiable ℝ (fun v : Velocity => ‖v‖ ^ 2) :=
    fun v => (hasStrictFDerivAt_norm_sq v).hasFDerivAt.differentiableAt
  exact hw.prodMk ((hw.smul differentiable_id).prodMk ((hw.mul hr).prodMk
    (hj.prodMk (differentiable_id.inner ℝ hj))))

theorem BoundedField.sample_deriv (h : BoundedField J B) (v : Velocity) :
    ‖fderiv ℝ (sample J) v‖ ≤ B * bracket v := by
  have hw := contDiff_weight.differentiable le_rfl
  have hj := h.smooth.differentiable le_rfl
  have hb : 5 ≤ B * bracket v :=
    h.large.trans (le_mul_of_one_le_right (by linarith [h.large]) (bracket_ge_one v))
  have hd := h.derivatives v
  rw [gradient, LinearIsometryEquiv.norm_map] at hd
  have hu := (hw v).smul differentiableAt_fun_id
  have hr := (hw v).mul (hasStrictFDerivAt_norm_sq v).hasFDerivAt.differentiableAt
  have hk := differentiableAt_fun_id.inner ℝ (hj v)
  have hq := (hj v).prodMk hk
  refine pair_bound (hw v) (hu.prodMk (hr.prodMk hq)) ?_
    (pair_bound hu (hr.prodMk hq) ?_ (pair_bound hr hq ?_ (pair_bound (hj v) hk ?_ ?_)))
  · refine (norm_fderiv_weight v).trans ((div_le_self (by norm_num)
      (one_le_pow₀ (bracket_ge_one v))).trans ?_)
    linarith
  · exact (norm_fderiv_weight_velocity v).trans (by linarith)
  · exact (norm_fderiv_weight_norm_sq v).trans hb
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hd
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hd

theorem BoundedField.average_deriv (h : BoundedField J B) (V : Configuration N) (i : Fin N) :
    DifferentiableAt ℝ (fun v => average J (Function.update V i v)) (V i) ∧
    ‖fderiv ℝ (fun v => average J (Function.update V i v)) (V i)‖ ≤ B * bracket (V i) / N := by
  let b := ∑ j ∈ univ.erase i, sample J (V j)
  have he : (fun v => average J (Function.update V i v)) =
      fun v => (N : ℝ)⁻¹ • (sample J v + b) := by
    funext v
    rw [average, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 2
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  have hd := (h.sample_diff (V i)).hasFDerivAt.add_const b
  have ha := hd.const_smul (N : ℝ)⁻¹
  refine ⟨ha.differentiableAt, ?_⟩
  change ‖fderiv ℝ ((N : ℝ)⁻¹ • (fun x => sample J x + b)) (V i)‖ ≤ _
  rw [ha.fderiv, norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h.sample_deriv _) (by positivity)

end ProjectedDefect
end FengWangKac
