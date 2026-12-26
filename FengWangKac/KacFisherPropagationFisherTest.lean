import FengWangKac.KacFisherPropagationExchangeCost

/-!
# A quadratic test for the Fisher bound

Completing the square against a compact vector field yields a
variational inequality involving only scalar compact observables
and the coordinate Fisher cost. The supporting weight is identically
one on the field, so integration by parts introduces no cutoff term.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {F W : Configuration N → ℝ} {X : Configuration N → Velocity}

private theorem complete_square (p q : Velocity) (b : ℝ) :
    0 ≤ ‖p‖^2 + b^2 * ‖q‖^2 + 2*b * ⟪p,q⟫_ℝ := by
  have h := sq_nonneg ‖p + b • q‖
  rw [norm_add_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right] at h
  linarith only [h]

private theorem pointwise (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V)
    (hw : ∀ V, 0 ≤ W V) (hx : ContDiff ℝ 1 X) (ho : ∀ V ∈ tsupport X, W V = 1)
    (i : Fin N) (b : ℝ) (V : Configuration N) :
    2*b * (particleDivergence X i V * F V) ≤
      W V * cost (injectionAt i) F V + b^2 * (‖X V‖^2 * F V) +
        2*b * particleDivergence (fun U => F U • X U) i V := by
  have hd := hf.differentiable (by simp) V
  rw [particleDivergence_smul hd (hx.differentiable le_rfl V),cost_particle hf hp]
  by_cases hv : X V = 0
  · have h := mul_nonneg (hw V)
      (mul_nonneg (sq_nonneg ‖particleGradient (log ∘ F) i V‖) (hp V).le)
    rw [hv,inner_zero_right,norm_zero]
    linarith only [h]
  let A := particleGradient (log ∘ F) i V
  have he : particleGradient F i V = F V • A := by
    change _ = F V • particleGradient (fun U => log (F U)) i V
    rw [particleGradient_log hd (hp V).ne',smul_inv_smul₀ (hp V).ne']
  rw [ho V (subset_tsupport _ hv),he,real_inner_smul_left]
  have h := mul_nonneg (complete_square A (X V) b) (hp V).le
  unfold A at *
  linarith only [h]

theorem compact_sq_norm (hk : HasCompactSupport X) :
    HasCompactSupport (fun V => ‖X V‖^2) :=
  hk.comp_left (g := fun x => ‖x‖^2) (by simp)

private theorem scalar_test {A B C D : Configuration N → ℝ}
    (ha : Integrable A) (hb : Integrable B) (hc : Integrable C) (hd : Integrable D)
    (h0 : (∫ V, D V) = 0) (b : ℝ)
    (h : ∀ V, 2*b*A V ≤ B V + b^2*C V + 2*b*D V) :
    2*b*(∫ V, A V) ≤ (∫ V, B V) + b^2*(∫ V, C V) := by
  have ht := integral_mono (ha.const_mul (2*b))
    ((hb.add'' (hc.const_mul (b^2))).add'' (hd.const_mul (2*b))) h
  rw [integral_add (hb.add'' (hc.const_mul (b^2))) (hd.const_mul (2*b)),
    integral_add hb (hc.const_mul (b^2)),integral_const_mul,integral_const_mul,
    integral_const_mul,h0,mul_zero,add_zero] at ht
  exact ht

private theorem div_integrable (hx : ContDiff ℝ 1 X) (hk : HasCompactSupport X) (i : Fin N) :
    Integrable (particleDivergence X i) :=
  (continuous_particleDivergence hx i).integrable_of_hasCompactSupport (compact_div_one hk i)

private theorem int_prod {A B : Configuration N → ℝ} (ha : Continuous A)
    (ha' : HasCompactSupport A) (hb : Continuous B) : Integrable (fun V => A V * B V) :=
  (ha.mul hb).integrable_of_hasCompactSupport ha'.mul_right

private theorem smul_div_zero (hf : ContDiff ℝ 1 F)
    (hx : ContDiff ℝ 1 X) (hk : HasCompactSupport X) (i : Fin N) :
    Integrable (particleDivergence (fun U => F U • X U) i) ∧
      (∫ V, particleDivergence (fun U => F U • X U) i V) = 0 :=
  ⟨div_integrable (hf.smul hx) hk.smul_left i,
    integral_particleDivergence_one (hf.smul hx) hk.smul_left i⟩

theorem fisher_test (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) (hw : AllWeights W)
    (hx : ContDiff ℝ 1 X) (hk : HasCompactSupport X) (ho : ∀ V ∈ tsupport X, W V = 1)
    (i : Fin N) (b : ℝ) :
    2*b * (∫ V, particleDivergence X i V * F V) ≤
      average W (cost (injectionAt i) F) + b^2 * (∫ V, ‖X V‖^2 * F V) := by
  have hd := int_prod (continuous_particleDivergence hx i) (compact_div_one hk i) hf.continuous
  have hi := int_prod hw.1 hw.2.1 (cost_continuous (injectionAt i) hf hp)
  have hj := int_prod (hx.continuous.norm.pow 2) (compact_sq_norm hk) hf.continuous
  have hm := smul_div_zero (hf.of_le (by simp)) hx hk i
  exact scalar_test hd hi hj hm.1 hm.2 b (pointwise hf hp hw.2.2.1 hx ho i b)

end FengWangKac.KacFisherPropagation
