import FengWangKac.WeakMassProduct

/-!
# Compact tests of the classical Landau equation

This identity precedes all estimates on the spatial derivatives at
infinity. Two compactly supported divergences cancel the mixed gradient
terms by symmetry. The remaining Coulomb drift paired with the gradient
of the product accounts for the entire reaction term.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac
open WeakMass Bernstein

variable {f φ : Velocity → ℝ} {K a : ℝ}

theorem FluxWeight.continuous_frameLaplacian (hw : FluxWeight f K a)
    (hφ : ContDiff ℝ ∞ φ) (σ : Velocity → DiffusionFrame)
    (hσ : ∀ v p, frameQuadratic (σ v) p = landauQuadratic f v p) :
    Continuous (fun v => frameLaplacian (σ v) φ v) := by
  simp_rw [fun v => laplacian hw hφ v _ (hσ v)]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (smooth_D (smooth_D hφ _) _).continuous.mul (hw.bilinear_contDiff _ _).continuous

/-- Test the double divergence of the diffusion matrix against a compact
function. The density in the coefficient need only be continuous. -/
theorem FluxWeight.weak_matrix_trace (hw : FluxWeight f K a) (hf : Continuous f)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (σ : Velocity → DiffusionFrame)
    (hσ : ∀ v p, frameQuadratic (σ v) p = landauQuadratic f v p) :
    Integrable (fun v => frameLaplacian (σ v) φ v) ∧
      (∫ v, frameLaplacian (σ v) φ v) = -8 * π * ∫ v, f v * φ v := by
  obtain ⟨hi,he⟩ := divergence_integral hw (contDiff_const (c := (1 : ℝ))) hφ (.inr hc)
  obtain ⟨hd,ht⟩ := hw.coulomb_weak_trace hf (hφ.of_le (by simp)) hc
  have h : (fun v => frameLaplacian (σ v) φ v) =
      fun v => divergence f (fun _ => 1) φ v + 2 * drift f φ v := by
    funext v
    rw [divergence_eq hw contDiff_const hφ v _ (hσ v)]
    have hz : mixed f (fun _ => 1) φ v = 0 := by simp [mixed, D]
    rw [hz]
    ring
  rw [h, integral_add hi (hd.const_mul 2), he, integral_const_mul, ht]
  exact ⟨hi.add (hd.const_mul _),by ring⟩

private theorem weak_mass_difference (hw : FluxWeight f K a) (hf : ContDiff ℝ ∞ f)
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
theorem FluxWeight.weak_mass (hw : FluxWeight f K a) (hf : ContDiff ℝ ∞ f)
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

end FengWangKac
