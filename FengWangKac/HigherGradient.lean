import FengWangKac.HigherScoreBasis
import FengWangKac.BernsteinIdentity

/-!
# The first-order inequality needed for the Hessian estimate

We use the Hessian absorption theorem at twice the score direction
and then divide by two. This leaves half of the original dissipation
available for the comparison at the next order.
-/

noncomputable section
open Real Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac.Higher
open Bernstein

variable {f : Velocity → ℝ} {σ : Velocity → DiffusionFrame} {A B c G : ℝ}

private theorem half_hessian (h : LandauAnisotropicBounds f A c)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x,y⟫_ℝ = ⟪H y,x⟫_ℝ)
    (hs : ∀ x r, frameQuadratic (σ x) r = landauQuadratic f x r) (v p : Velocity) :
    -(∑ i, ‖H (σ v i)‖ ^ 2) + 2 * fderiv ℝ (fun x => frameHessian (σ x) H) v p ≤
      24 * A ^ 2 / c ^ 2 * landauQuadratic f v p := by
  have he : landauQuadratic f v ((2 : ℝ) • p) = 4 * landauQuadratic f v p := by
    rw [← hs, ← hs]
    simp only [frameQuadratic, real_inner_smul_left, mul_pow, Finset.mul_sum]
    norm_num
  have hh := h.hessian_absorb H hH σ hs v ((2 : ℝ) • p)
  rw [he, map_smul, smul_eq_mul] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

def scoreCost (A c B G : ℝ) := (24 * A ^ 2 / c ^ 2 + 2 * (A / c) * G) * A + 16 * π * B

theorem scoreCost_pos (ha : 0 < A) (hc : 0 < c) (hb : 0 < B) (hg : 0 ≤ G) :
    0 < scoreCost A c B G := by unfold scoreCost; positivity

private theorem derivative_terms (h : LandauAnisotropicBounds f A c)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x,y⟫_ℝ = ⟪H y,x⟫_ℝ)
    (hs : ∀ x r, frameQuadratic (σ x) r = landauQuadratic f x r) (v p : Velocity)
    (hw : f v * bracket v ≤ B) (hg : ‖p‖ ≤ G * bracket v) :
    -2 * (∑ i, ‖H (σ v i)‖ ^ 2) + 2 * fderiv ℝ (fun x => frameHessian (σ x) H) v p +
      2 * fderiv ℝ (fun x => landauQuadratic f x p) v p + 16 * π * f v * ‖p‖ ^ 2 ≤
    -(∑ i, ‖H (σ v i)‖ ^ 2) + scoreCost A c B G * (‖p‖ ^ 2 / bracket v) := by
  have hv := bracket_pos v
  have ha := h.upper_pos
  have hc := h.lower_pos
  have hg' := (div_le_iff₀ hv).mpr hg
  have hG := (div_nonneg (norm_nonneg _) hv.le).trans hg'
  have h₁ := half_hessian h H hH hs v p
  have h₂ := (le_abs_self _).trans (h.cubic_control v p)
  have h₃ := ((h.frame_bounds v (σ v) (hs v)).1 p).2
  rw [hs] at h₃
  have hq := h.quadratic_nonneg v p
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ A / c)) hq
  have h₅ := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 24 * A ^ 2 / c ^ 2 + 2 * (A / c) * G)
  have h₆ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hv).mpr hw)
    (by positivity : 0 ≤ 16 * π * ‖p‖ ^ 2)
  unfold scoreCost
  simp only [div_eq_mul_inv] at h₁ h₂ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₄,h₅,h₆]

theorem score_inequality {u : ℝ → Velocity → ℝ} {S : ℝ → Velocity → DiffusionFrame} {t : ℝ}
    (h : IsClassicalLandauSolution u S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x) (ht : 0 < t)
    (ha : LandauAnisotropicBounds (u t) A c) (v : Velocity)
    (hw : u t v * bracket v ≤ B) (hg : ‖logGradient (u t) v‖ ≤ G * bracket v) :
    scoreOperator (S t v) (logGradient (u t) v) (fun s => bernsteinX (u s)) t v ≤
      -scoreEnergy (S t v) (u t) v + scoreCost A c B G * (bernsteinX (u t) v / bracket v) := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  have hd : Differentiable ℝ (logGradient (u t)) :=
    (smooth_gradient (hf.log fun x => (hp t ht x).ne')).differentiable (by simp)
  rw [scoreEnergy_eq hd, h.bernsteinX_equation hu hp ht ha.differentiable]
  exact derivative_terms ha (logHessian (u t) v) (logHessian_symmetric hf (hp t ht) v)
    (h.factor t ht) v _ hw hg

end FengWangKac.Higher
