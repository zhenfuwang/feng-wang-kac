import FengWangKac.ProjectedDefectWeight
import FengWangKac.ReferenceEvolution
import FengWangKac.ParticleCalculus

/-!
# The two weighted scores in Lemma 5.12

The derivative of the product of the weight and the reference density
gives the first observable. Testing also against a velocity coordinate
recovers the second one. All integrations by parts use integrable functions.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {G H : ℝ}

private theorem gradient_coord (f : Velocity → ℝ) (v : Velocity) (k : Fin 3) :
    gradient f v k = fderiv ℝ f v (EuclideanSpace.single k 1) := by
  have h := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient f v)
  simpa only [gradient, toDual_symm_apply, star_trivial, one_mul] using h.symm

private theorem fderiv_coord (v : Velocity) (k : Fin 3) :
    fderiv ℝ (fun w : Velocity => w k) v (EuclideanSpace.single k 1) = 1 := by
  have he : fderiv ℝ (fun w : Velocity => w k) v = EuclideanSpace.proj (𝕜 := ℝ) k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv
  rw [he]
  simp

theorem radialWeightScore_eq (f : Velocity → ℝ) (v : Velocity) :
    radialWeightScore f v = 3 * weight v + ⟪v, weightScore f v⟫_ℝ := by
  have hdiv : velocityDivergence (fun w => w) v = 3 := by
    simp [velocityDivergence, gradient_coord, fderiv_coord]
  rw [radialWeightScore, velocityDivergence_smul (contDiff_weight.differentiable le_rfl v)
    differentiableAt_fun_id, hdiv, weightScore, inner_add_right, real_inner_smul_right,
    real_inner_comm (gradient weight v)]
  ring

theorem FluxBounds.weightScore_continuous (h : FluxBounds f G H) :
    Continuous (weightScore f) :=
  ((toDual ℝ Velocity).symm.continuous.comp
    (contDiff_weight.continuous_fderiv le_rfl)).add (continuous_weight.smul h.diff.continuous)

theorem FluxBounds.radialWeightScore_continuous (h : FluxBounds f G H) :
    Continuous (radialWeightScore f) := by
  simp_rw [show radialWeightScore f = _ from funext (radialWeightScore_eq f)]
  exact (continuous_const.mul continuous_weight).add (continuous_id.inner h.weightScore_continuous)

theorem FluxBounds.weightScore_decay (h : FluxBounds f G H) (v : Velocity) :
    ‖weightScore f v‖ * bracket v ≤ 3 + G := by
  have hb := bracket_pos v
  have h1 := bracket_ge_one v
  have hG := h.gradient_nonneg
  have ha : ‖_root_.gradient weight v‖ * bracket v ≤ 3 := by
    rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    exact (mul_le_mul (norm_fderiv_weight v) (le_self_pow₀ h1 (by decide : 4 ≠ 0))
      hb.le (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hx : ‖weight v • logGradient f v‖ * bracket v ≤ G := by
    rw [norm_smul, Real.norm_of_nonneg (weight_pos v).le]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h.gradient v) (weight_pos v).le) hb.le).trans ?_
    rw [weight]
    field_simp
    nlinarith
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hb.le).trans ?_
  rw [add_mul]
  exact add_le_add ha hx

theorem FluxBounds.weightScore_bound (h : FluxBounds f G H) (v : Velocity) :
    ‖weightScore f v‖ ≤ 3 + G :=
  (le_mul_of_one_le_right (norm_nonneg _) (bracket_ge_one v)).trans (h.weightScore_decay v)

theorem FluxBounds.radialWeightScore_bound (h : FluxBounds f G H) (v : Velocity) :
    |radialWeightScore f v| ≤ 6 + G := by
  rw [radialWeightScore_eq]
  refine (abs_add_le _ _).trans ?_
  have h₁ := (abs_real_inner_le_norm v (weightScore f v)).trans
    ((mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg _)).trans
      ((mul_comm _ _).le.trans (h.weightScore_decay v)))
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (weight_pos v).le)]
  linarith only [h₁, (weight_moments v).1]

private theorem weighted_derivative (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (v : Velocity) (k : Fin 3) :
    fderiv ℝ (fun w => weight w * f w) v (EuclideanSpace.single k 1) =
      (f v • weightScore f v) k := by
  have he : gradient (fun w => weight w * f w) v =
      weight v • gradient f v + f v • gradient weight v := by
    simp only [gradient, fderiv_fun_mul (contDiff_weight.differentiable le_rfl v) (hd v),
      map_add, map_smulₛₗ, starRingEnd_apply, star_trivial]
  rw [← gradient_coord, he, gradient_eq_density_smul_logGradient hd hp,
    weightScore, smul_add, smul_comm (f v), add_comm]

private theorem weighted_ibp (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (hf : Integrable f) (k : Fin 3)
    (u : Velocity → ℝ) (hu : Differentiable ℝ u) (hu' : ∀ v, ‖u v‖ ≤ bracket v)
    (d : ℝ) (he : ∀ v, fderiv ℝ u v (EuclideanSpace.single k 1) = d) :
    Integrable (fun v => u v * (f v • weightScore f v) k) ∧
    (∫ v, u v * (f v • weightScore f v) k) = - ∫ v, d * (weight v * f v) := by
  have hi : Integrable (fun v => weight v * f v) :=
    hf.bdd_mul' continuous_weight.aestronglyMeasurable (c := 1) (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (weight_pos v).le]
      exact (weight_moments v).1)
  have hiu : Integrable (fun v => u v * (weight v * f v)) := by
    simp_rw [← mul_assoc]
    apply hf.bdd_mul' (hu.continuous.mul continuous_weight).aestronglyMeasurable (c := 1)
    filter_upwards with v
    rw [norm_mul, Real.norm_of_nonneg (weight_pos v).le]
    refine (mul_le_mul_of_nonneg_right (hu' v) (weight_pos v).le).trans ?_
    rw [weight, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (le_self_pow₀ (bracket_ge_one v) (by decide))
      (pow_nonneg (bracket_pos v).le _)
  have hil : Integrable (fun v => u v * (f v • weightScore f v) k) := by
    have hmeas := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp
      (hd.continuous.smul h.weightScore_continuous)
    apply (hf.mul_const (3 + G)).mono' (hu.continuous.mul hmeas).aestronglyMeasurable
    filter_upwards with v
    rw [Function.comp_apply, norm_mul, PiLp.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (hp v).le,
      mul_left_comm, mul_comm ‖u v‖]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (PiLp.norm_apply_le (weightScore f v) k)
      (hu' v) (norm_nonneg _) (norm_nonneg _)).trans (h.weightScore_decay v)) (hp v).le
  refine ⟨hil, ?_⟩
  have hi' := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u) (g := fun v => weight v * f v) (v := EuclideanSpace.single k 1) (μ := volume)
    (by simp_rw [he]; exact hi.const_mul d)
    (by simp_rw [weighted_derivative hd hp]; exact hil)
    hiu hu ((contDiff_weight.differentiable le_rfl).mul hd)
  simpa only [he, weighted_derivative hd hp] using hi'

theorem FluxBounds.weightScore_centered (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (hf : Integrable f) : (∫ v, f v • weightScore f v) = 0 := by
  have hi : Integrable (fun v => f v • weightScore f v) := by
    apply (hf.mul_const (3 + G)).mono'
      (hd.continuous.smul h.weightScore_continuous).aestronglyMeasurable
    filter_upwards with v
    rw [norm_smul, Real.norm_of_nonneg (hp v).le]
    exact mul_le_mul_of_nonneg_left (h.weightScore_bound v) (hp v).le
  ext k
  have he := (weighted_ibp h hd hp hf k (fun _ => 1) (differentiable_const _)
    (by simpa using bracket_ge_one) 0 (by simp)).2
  have hid := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k).integral_comp_comm hi
  simpa using hid.symm.trans (by simpa using he : (∫ v, (f v • weightScore f v) k) = 0)

theorem FluxBounds.radialWeightScore_centered (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (hf : Integrable f) :
    (∫ v, radialWeightScore f v * f v) = 0 := by
  have hi : Integrable (fun v => weight v * f v) :=
    hf.bdd_mul' continuous_weight.aestronglyMeasurable (c := 1) (ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (weight_pos v).le]
      exact (weight_moments v).1)
  have he (k : Fin 3) := weighted_ibp h hd hp hf k (fun v => v k)
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable
    (fun v => (PiLp.norm_apply_le v k).trans (norm_le_bracket v)) 1 (fun v => fderiv_coord v k)
  have heq (v : Velocity) : radialWeightScore f v * f v =
      3 * (weight v * f v) + ∑ k : Fin 3, v k * (f v • weightScore f v) k := by
    rw [radialWeightScore_eq, add_mul, mul_assoc, mul_comm ⟪_, _⟫_ℝ, ← real_inner_smul_right,
      real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  simp_rw [heq]
  rw [integral_add (hi.const_mul _) (integrable_finset_sum _ fun k _ => (he k).1),
    integral_const_mul, integral_finset_sum _ (fun k _ => (he k).1)]
  simp only [fun k => (he k).2, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

end FengWangKac
