import FengWangKac.CoulombTraceScore

/-!
# A compact test of one column of the Coulomb matrix

Contracting the differentiated convolution against a basis and moving
the derivative to the compact test gives the distributional divergence,
including the singular point at the fixed partner.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

variable {g : Velocity → ℝ}

private theorem compact_weight (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, FluxWeight g C 1 := by
  let h (v : Velocity) := g v * (bracket v ^ 2 * exp (‖v‖ ^ 2))
  have h₁ : Continuous h := by unfold h bracket; fun_prop
  have h₂ : HasCompactSupport h := hc.mul_right
  obtain ⟨C,hC⟩ := h₂.exists_bound_of_continuous h₁
  refine ⟨C,hg.aestronglyMeasurable,(norm_nonneg _).trans (hC 0),zero_lt_one,?_⟩
  filter_upwards with v
  have hb := hC v
  unfold h at hb
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le),
    ← mul_assoc] at hb
  rw [neg_one_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact hb

private theorem compact_deriv (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∃ B ≥ (0:ℝ), ∀ v, ‖fderiv ℝ g v‖ ≤ B * exp (-1 * ‖v‖ ^ 2) := by
  let h (v : Velocity) := ‖fderiv ℝ g v‖ * exp (‖v‖ ^ 2)
  have h₁ : Continuous h := (hg.continuous_fderiv le_rfl).norm.mul (by fun_prop)
  have h₂ : HasCompactSupport h := (hc.fderiv ℝ).norm.mul_right
  obtain ⟨C,hC⟩ := h₂.exists_bound_of_continuous h₁
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun v => ?_⟩
  rw [neg_one_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact (Real.le_norm_self (h v)).trans (hC v)

private theorem basis_expand (L : Velocity →L[ℝ] ℝ) (x : Velocity) :
    (∑ i : Fin 3, ⟪EuclideanSpace.single i 1,x⟫_ℝ * L (EuclideanSpace.single i 1)) = L x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i) : e i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply _ _ _
  have h := congrArg L (e.sum_repr' x)
  simp only [map_sum,map_smul,smul_eq_mul,he] at h
  exact h

theorem compact_trace (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (y p : Velocity) :
    (∫ x, fderiv ℝ g x (coulomb (y-x) p) + 2 * coulombScalar p (y-x) * g x) = 0 := by
  obtain ⟨K,hK⟩ := compact_weight hg.continuous hc
  obtain ⟨B,hB,hb⟩ := compact_deriv hg hc
  let e (i : Fin 3) : Velocity := EuclideanSpace.single i 1
  have hi (i : Fin 3) : Integrable
      (fun x => ⟪e i,coulomb (y-x) p⟫_ℝ * fderiv ℝ g x (e i)) := by
    obtain ⟨_,hw⟩ := compact_weight ((hg.continuous_fderiv le_rfl).clm_apply
      (continuous_const (y := e i))) ((hc.fderiv ℝ).comp_left
      (g := fun L : Velocity →L[ℝ] ℝ => L (e i)) rfl)
    exact hw.bilinear_integrable y (e i) p
  have ht := hK.trace_landauBilinear y p
  simp only [hK.bilinear_transfer (hg.differentiable le_rfl) hB hb] at ht
  change (∑ i, ∫ x, ⟪e i,coulomb (y-x) p⟫_ℝ * fderiv ℝ g x (e i)) = _ at ht
  rw [← integral_finset_sum _ (fun i _ => hi i)] at ht
  have hx := integrable_finset_sum Finset.univ fun i _ => hi i
  simp only [e,basis_expand] at ht hx
  simp_rw [mul_assoc (2:ℝ)]
  rw [integral_add hx ((hK.moment_integrable y p).const_mul 2),ht,
    integral_const_mul,coulombMoment]
  ring

end FengWangKac.MomentGrowth
