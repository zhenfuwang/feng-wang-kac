import FengWangKac.MacroscopicForm
import FengWangKac.RenyiGaussian

/-!
# Uniform lower bounds from a common Gaussian minorant

The proof of Lemma 5.2 can be made uniform before minimizing in the
intercept. The Gaussian minorant gives a strictly positive integral for
every nonzero affine function squared. Compactness of the unit sphere
in the space of affine functions then gives a common neighborhood of
the Gaussian moments. Linearity transfers this neighborhood to every
density above the same Gaussian.
-/

noncomputable section
open MeasureTheory Real Metric
open scoped InnerProductSpace

namespace FengWangKac

variable {l L : ℝ} {f : Velocity → ℝ}

private theorem macroForm_positive (hf : Integrable f) (hc : Continuous f)
    (hp : ∀ v, 0 < f v) (x : Velocity × ℝ) (hx : x ≠ 0) :
    0 < macroForm x (macroMean f) := by
  obtain ⟨v, hv⟩ : ∃ v : Velocity, ⟪v, x.1⟫_ℝ - x.2 ≠ 0 := by
    by_cases h : x.2 = 0
    · have hu : x.1 ≠ 0 := fun he => hx (Prod.ext he h)
      exact ⟨x.1, by rw [h, sub_zero]; exact mt inner_self_eq_zero.mp hu⟩
    · exact ⟨0, by simpa using h⟩
  rw [(macroForm_mean hf x).2]
  refine integral_pos_of_integrable_nonneg_nonzero (x := v) ?_ (macroForm_mean hf x).1 ?_ ?_
  · exact hc.mul (continuous_weight.mul
      (((continuous_id.inner continuous_const).sub continuous_const).pow 2))
  · exact fun w => mul_nonneg (hp w).le (mul_nonneg (weight_pos w).le (sq_nonneg _))
  · exact mul_ne_zero (hp v).ne' (mul_ne_zero (weight_pos v).ne' (pow_ne_zero _ hv))

private theorem macroForm_uniform_near {w : MacroMoments}
    (hp : ∀ x : Velocity × ℝ, x ≠ 0 → 0 < macroForm x w) :
    ∃ r > (0 : ℝ), ∀ z : MacroMoments, dist z w < r →
      ∀ x : Velocity × ℝ, r / 2 * ‖x‖ ^ 2 ≤ macroForm x z := by
  let S := sphere (0 : Velocity × ℝ) 1
  let G : Set ((ℝ × MacroMoments) × (Velocity × ℝ)) :=
    {p | p.1.1 < macroForm p.2 p.1.2}
  have hc : Continuous (fun p : (ℝ × MacroMoments) × (Velocity × ℝ) =>
      (p.1.2,p.2)) := by fun_prop
  have hv : Continuous (fun p : (ℝ × MacroMoments) × (Velocity × ℝ) =>
      p.1.1) := by fun_prop
  have hg : Continuous (fun p : (ℝ × MacroMoments) × (Velocity × ℝ) =>
      macroForm p.2 p.1.2) := by
    have h := continuous_macroForm.comp hc
    exact h
  have ho : IsOpen G := by
    have h := isOpen_lt hv hg
    exact h
  have ht : {(0, w)} ×ˢ S ⊆ G := by
    rintro ⟨⟨c,z⟩,x⟩ ⟨h,hx⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    have hx' : ‖x‖ = 1 := by simpa [S, mem_sphere] using hx
    exact hp x (norm_ne_zero_iff.mp (hx'.trans_ne one_ne_zero))
  obtain ⟨U,W,hU,_,hw,hS,hUW⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho ht
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hw (Set.mem_singleton _)))
  refine ⟨r, hr, ?_⟩
  intro z hz x
  have hu : (r / 2, z) ∈ U := hrU (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact ⟨by linarith, hz⟩)
  by_cases hx : x = 0
  · subst x
    simp [macroForm_apply, macroQuadratic, macroLinear]
  let y := ‖x‖⁻¹ • x
  have hy : y ∈ S := by
    rw [show S = sphere 0 1 by rfl, mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hx
  have he : r / 2 < macroForm y z := hUW (show ((r / 2,z),y) ∈ U ×ˢ W from ⟨hu, hS hy⟩)
  have heq : ‖x‖ • y = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
  calc
    _ ≤ ‖x‖ ^ 2 * macroForm y z := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left he.le (sq_nonneg _)
    _ = _ := by rw [← macroForm_smul, heq]

/-- A single neighborhood and lower bound work for every density with
the given two-sided Gaussian profile. Only the lower envelope is used. -/
theorem macroForm_uniform (hl : 0 < l) (hL : 0 < L) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ f, GaussianProfile l L f →
      ∀ z : MacroMoments, dist z (macroMean f) < 2 * δ →
        ∀ x : Velocity × ℝ, 2 * c * ‖x‖ ^ 2 ≤ macroForm x z := by
  let g := fun v : Velocity => l * exp (-L * ‖v‖ ^ 2)
  have hg : Integrable g := by
    have he := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Velocity) hL
    exact (Integrable.of_integral_ne_zero (he.trans_ne (by positivity))).const_mul _
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨r,hr,h⟩ := macroForm_uniform_near
    (macroForm_positive hg hc (fun v => mul_pos hl (exp_pos _)))
  refine ⟨r / 4, by positivity, r / 2, by positivity, ?_⟩
  intro f hf z hz x
  have hd : dist (macroMean g + (z - macroMean f)) (macroMean g) < r := by
    rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm]
    linarith
  have hm : macroForm x (macroMean g) ≤ macroForm x (macroMean f) := by
    rw [(macroForm_mean hg x).2, (macroForm_mean hf.integrable x).2]
    refine integral_mono_ae (macroForm_mean hg x).1 (macroForm_mean hf.integrable x).1 ?_
    filter_upwards [hf.lower] with v hv
    exact mul_le_mul_of_nonneg_right hv (mul_nonneg (weight_pos v).le (sq_nonneg _))
  have hu := h _ hd x
  rw [map_add, map_sub] at hu
  linarith

end FengWangKac
