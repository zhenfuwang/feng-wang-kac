import FengWangKac.LocalLandauFiniteTrace

/-!
# The weak form for continuous probability densities with Hardy bounds

The integrated product rule uses the compact support of either
factor. The convolved coefficients need only local regularity.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac.FiniteCeiling.Data
open WeakMass Bernstein

variable {f u g φ : Velocity → ℝ} {I : ℝ}

private theorem compact_derivative {u : Velocity → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (p : Velocity) :
    Integrable (D p u) ∧ (∫ v, D p u v) = 0 := by
  have hi : Integrable (D p u) :=
    ((hu.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ p)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := u) (v := p)
    (by simp) (by simpa using hi) (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (differentiable_const _) (hu.differentiable le_rfl)
  refine ⟨hi,?_⟩
  unfold D
  simpa using h

theorem divergence_integral (hw : Data f I) (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport u ∨ HasCompactSupport g) :
    Integrable (divergence f u g) ∧ (∫ v, divergence f u g v) = 0 := by
  let F (i j : Fin 3) (v : Velocity) :=
    u v * D (axis j) g v * landauBilinear f v (axis i) (axis j)
  have he (i j) : Integrable (D (axis i) (F i j)) ∧ (∫ v, D (axis i) (F i j) v) = 0 := by
    have h₁ : ContDiff ℝ 1 (F i j) :=
      ((hu.mul (smooth_D hg _)).of_le (by simp)).mul (hw.bilinear_contDiff _ _)
    have h₂ : HasCompactSupport (F i j) := by
      have h' : HasCompactSupport (u * D (axis j) g) := by
        rcases hc with hc | hc
        · exact hc.mul_right
        · exact (hc.fderiv_apply ℝ _).mul_left
      exact h'.mul_right
    exact compact_derivative h₁ h₂ _
  have hi (i) (_ : i ∈ univ) : Integrable (fun v => ∑ j, D (axis i) (F i j) v) :=
    integrable_finset_sum _ fun j _ => (he i j).1
  refine ⟨integrable_finset_sum _ hi,?_⟩
  change (∫ v, ∑ i, ∑ j, D (axis i) (F i j) v) = 0
  rw [integral_finset_sum _ hi]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (he i j).1]
  exact sum_eq_zero fun j _ => (he i j).2

private theorem D_product (hu : Differentiable ℝ u) (hg : Differentiable ℝ g) (p v : Velocity) :
    D p (fun x => u x * g x) v = D p u v * g v + u v * D p g v := by
  simp only [D, fderiv_fun_mul (hu v) (hg v), ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  ring

private theorem product_entry (hw : Data f I) (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (v : Velocity) (i j : Fin 3) :
    D (axis i) (fun x => u x * D (axis j) g x * landauBilinear f x (axis i) (axis j)) v =
      D (axis i) u v * D (axis j) g v * landauBilinear f v (axis i) (axis j) +
      u v * (D (axis i) (D (axis j) g) v * landauBilinear f v (axis i) (axis j)) +
      u v * D (axis j) g v * D (axis i) (fun x => landauBilinear f x (axis i) (axis j)) v := by
  have h₁ := hu.differentiable (by simp)
  have h₂ := (smooth_D hg (axis j)).differentiable (by simp)
  rw [D_product (h₁.fun_mul h₂) ((hw.bilinear_contDiff _ _).differentiable le_rfl),
    D_product h₁ h₂]
  ring

private theorem first_order (hw : Data f I) (u g : Velocity → ℝ) (v : Velocity) :
    (∑ i, ∑ j, u v * D (axis j) g v *
      D (axis i) (fun x => landauBilinear f x (axis i) (axis j)) v) =
      -2 * u v * drift f g v := by
  rw [sum_comm, drift, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  have he : (∑ i, D (axis i) (fun x => landauBilinear f x (axis i) (axis j)) v) =
      -2 * coulombMoment f v (axis j) := hw.trace_landauBilinear v _
  rw [he, D]
  ring

/-- Expansion against an arbitrary test, even when the frame is not continuous. -/
theorem laplacian (hw : Data f I) (hg : ContDiff ℝ ∞ g)
    (v : Velocity) (S : DiffusionFrame)
    (hS : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    frameLaplacian S g v =
      ∑ i, ∑ j, D (axis i) (D (axis j) g) v * landauBilinear f v (axis i) (axis j) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : e i = axis i := EuclideanSpace.basisFun_apply _ _ _
  rw [laplacian_hessian hg, frame_hessian_expand e]
  refine sum_congr rfl fun i _ => ?_
  rw [frame_expand e]
  refine sum_congr rfl fun j _ => ?_
  have hd : ⟪fderiv ℝ (gradient g) v (e i),e j⟫_ℝ = D (e i) (D (e j) g) v := by
    simpa only [gradient_inner] using
      (D_inner_const ((smooth_gradient hg).differentiable (by simp) v) (e i) (e j)).symm
  rw [hd, frameBilinear_comm, hw.frameBilinear_eq v S hS, he, he]

theorem divergence_eq (hw : Data f I) (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (v : Velocity) (S : DiffusionFrame)
    (hS : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    divergence f u g v =
      mixed f u g v + u v * frameLaplacian S g v + -2 * u v * drift f g v := by
  rw [divergence, mixed, laplacian hw hg v S hS, ← first_order hw u g v]
  simp only [product_entry hw hu hg, sum_add_distrib, mul_sum]

theorem continuous_frameLaplacian (hw : Data f I)
    (hφ : ContDiff ℝ ∞ φ) (σ : Velocity → DiffusionFrame)
    (hσ : ∀ v p, frameQuadratic (σ v) p = landauQuadratic f v p) :
    Continuous (fun v => frameLaplacian (σ v) φ v) := by
  simp_rw [fun v => laplacian hw hφ v _ (hσ v)]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (smooth_D (smooth_D hφ _) _).continuous.mul (hw.bilinear_contDiff _ _).continuous

private theorem weak_mass_difference (hw : Data f I) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (v : Velocity) (S : DiffusionFrame)
    (hS : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    f v * (frameLaplacian S φ v - 4 * drift f φ v) =
      φ v * (frameLaplacian S f v + 8 * π * f v ^ 2) -
      ((divergence f φ f v - divergence f f φ v) +
        2 * drift f (fun x => f x * φ x) v + 8 * π * (f v * (f v * φ v))) := by
  rw [divergence_eq hw hφ hf v S hS, divergence_eq hw hf hφ v S hS,
    mixed_comm f φ f v, drift_product (hf.differentiable (by simp)) (hφ.differentiable (by simp))]
  ring

/-- Weak form of the nondivergence operator on a compact test. The right
side contains only the density, the diffusion and the Coulomb drift,
with neither derivatives of the density nor derivatives of the frame. -/
theorem weak_mass (hw : Data f I) (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (σ : Velocity → DiffusionFrame)
    (hσ : ∀ v p, frameQuadratic (σ v) p = landauQuadratic f v p) :
    (∫ v, φ v * (frameLaplacian (σ v) f v + 8 * π * f v ^ 2)) =
      ∫ v, f v * (frameLaplacian (σ v) φ v - 4 * ∑ j : Fin 3,
        fderiv ℝ φ v (EuclideanSpace.single j 1) * coulombMoment f v (EuclideanSpace.single j 1)) := by
  obtain ⟨hi₁,h₁⟩ := divergence_integral hw hφ hf (.inl hc)
  obtain ⟨hi₂,h₂⟩ := divergence_integral hw hf hφ (.inr hc)
  have hs : ContDiff ℝ 1 (fun x => f x * φ x) := (hf.mul hφ).of_le (by simp)
  have hk : HasCompactSupport (fun x => f x * φ x) := hc.mul_left
  obtain ⟨hi₃,h₃⟩ := hw.coulomb_weak_trace hf.continuous hs hk
  have hi₄ : Integrable (fun v => f v * (f v * φ v)) :=
    (hf.continuous.mul hs.continuous).integrable_of_hasCompactSupport hk.mul_left
  have hi : Integrable (fun v => φ v * (frameLaplacian (σ v) f v + 8 * π * f v ^ 2)) :=
    (hφ.continuous.mul ((hw.continuous_frameLaplacian hf σ hσ).add
      (continuous_const.mul (hf.continuous.pow 2)))).integrable_of_hasCompactSupport hc.mul_right
  change _ = ∫ v, f v * (frameLaplacian (σ v) φ v - 4 * drift f φ v)
  simp_rw [fun v => weak_mass_difference hw hf hφ v _ (hσ v)]
  have hj : Integrable (fun v => divergence f φ f v - divergence f f φ v +
      2 * drift f (fun x => f x * φ x) v) := (hi₁.sub' hi₂).add (hi₃.const_mul 2)
  have he : Integrable (fun v => divergence f φ f v - divergence f f φ v +
      2 * drift f (fun x => f x * φ x) v + 8 * π * (f v * (f v * φ v))) :=
    hj.add (hi₄.const_mul (8 * π))
  rw [integral_sub hi he,
    integral_add hj (hi₄.const_mul _), integral_add (hi₁.sub' hi₂) (hi₃.const_mul _),
    integral_sub hi₁ hi₂, h₁, h₂, integral_const_mul, integral_const_mul, h₃]
  ring

end FengWangKac.FiniteCeiling.Data
