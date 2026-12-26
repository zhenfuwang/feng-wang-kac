import FengWangKac.ContinuumBasic
import FengWangKac.MacroscopicGaussian

/-!
# A uniform covariance gap

The Gaussian lower envelope in the macroscopic coercivity argument is
also sufficient for the unweighted covariance. Test the three linear
functionals given by crossing a fixed vector with a coordinate vector.
The sum of their squared norms is twice the original squared norm.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace Matrix

namespace FengWangKac.Continuum

private def axis (i : Fin 3) : Velocity := EuclideanSpace.single i 1

private theorem cross_coordinate (v p : Velocity) (i : Fin 3) :
    ⟪v,cross p (axis i)⟫_ℝ = cross v p i := by
  have he : ⟪v,cross p (axis i)⟫_ℝ = ⟪cross v p,axis i⟫_ℝ := by
    rw [real_inner_comm _ v]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change v.ofLp ⬝ᵥ (p.ofLp ⨯₃ (axis i).ofLp) = (axis i).ofLp ⬝ᵥ (v.ofLp ⨯₃ p.ofLp)
    exact (triple_product_permutation _ _ _).symm
  rw [he]
  simp only [axis,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul]

private theorem sum_axes (p : Velocity) :
    (∑ i, ‖cross p (axis i)‖ ^ 2) = 2 * ‖p‖ ^ 2 := by
  have hp : (∑ i, p i ^ 2) = ‖p‖ ^ 2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using (EuclideanSpace.norm_sq_eq p).symm
  simp only [cross_norm_sq,axis,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,
    EuclideanSpace.norm_single,norm_one,one_mul,one_pow,mul_one,sum_sub_distrib,hp,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

/-- One constant for every density in a common two-sided Gaussian class. -/
theorem covariance_gap {l L : ℝ} (hl : 0 < l) (hL : 0 < L) :
    ∃ c > (0 : ℝ), ∀ f, GaussianProfile l L f → ∀ p : Velocity,
      Integrable (fun v => ‖cross v p‖ ^ 2 * f v) →
      c * ‖p‖ ^ 2 ≤ ∫ v, ‖cross v p‖ ^ 2 * f v := by
  obtain ⟨c,hc,δ,hδ,h⟩ := macroForm_uniform hl hL
  refine ⟨4 * c,by positivity,fun f hf p hi => ?_⟩
  let q := fun i => cross p (axis i)
  let g := fun i v => f v * (weight v * ⟪v,q i⟫_ℝ ^ 2)
  have h₁ (i : Fin 3) :
      Integrable (g i) ∧ 2 * c * ‖q i‖ ^ 2 ≤ ∫ v, g i v := by
    obtain ⟨hg,he⟩ := macroForm_mean hf.integrable (q i,0)
    have hm := h f hf (macroMean f) (by rw [dist_self]; positivity) (q i,0)
    rw [he] at hm
    simpa only [g,sub_zero,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      using And.intro hg hm
  have h₂ (v : Velocity) : (∑ i, g i v) ≤ ‖cross v p‖ ^ 2 * f v := by
    have he : (∑ i, ⟪v,q i⟫_ℝ ^ 2) = ‖cross v p‖ ^ 2 := by
      simpa only [q,cross_coordinate,Real.norm_eq_abs,sq_abs] using
        (EuclideanSpace.norm_sq_eq (cross v p)).symm
    have hw : weight v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one v))
    unfold g
    rw [← mul_sum,← mul_sum,he,mul_comm _ (f v)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hw) (hf.pos v).le
  calc
    _ = ∑ i, 2 * c * ‖q i‖ ^ 2 := by
      unfold q
      rw [← mul_sum,sum_axes]
      ring
    _ ≤ ∑ i, ∫ v, g i v := sum_le_sum fun i _ => (h₁ i).2
    _ = ∫ v, ∑ i, g i v := (integral_finset_sum _ fun i _ => (h₁ i).1).symm
    _ ≤ _ := integral_mono (integrable_finset_sum _ fun i _ => (h₁ i).1) hi h₂

end FengWangKac.Continuum
