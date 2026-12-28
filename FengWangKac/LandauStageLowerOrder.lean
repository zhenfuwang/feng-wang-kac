import FengWangKac.LandauStageHessian

/-! # Retaining half the score dissipation for the coupled estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

variable {G : ℝ}

private theorem half_hessian {b₁ : Velocity → DiffusionFrame} (h : LandauAnisotropicBounds f A c)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x,y⟫_ℝ = ⟪H y,x⟫_ℝ)
    (hs : ∀ x r, frameQuadratic (b₁ x) r = landauQuadratic f x r) (v p : Velocity) :
    -(∑ i, ‖H (b₁ v i)‖ ^ 2) + 2 * fderiv ℝ (fun x => frameHessian (b₁ x) H) v p ≤
      24 * A ^ 2 / c ^ 2 * landauQuadratic f v p := by
  have he : landauQuadratic f v ((2 : ℝ) • p) = 4 * landauQuadratic f v p := by
    rw [← hs, ← hs]
    simp only [frameQuadratic, real_inner_smul_left, mul_pow, Finset.mul_sum]
    norm_num
  have hh := h.hessian_absorb H hH b₁ hs v ((2 : ℝ) • p)
  rw [he, map_smul, smul_eq_mul] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh]

private theorem derivative_terms {b₁ : Velocity → DiffusionFrame} (h : LandauAnisotropicBounds f A c)
    (H : Velocity →L[ℝ] Velocity) (hH : ∀ x y, ⟪H x,y⟫_ℝ = ⟪H y,x⟫_ℝ)
    (hs : ∀ x r, frameQuadratic (b₁ x) r = landauQuadratic f x r) (v p : Velocity)
    (hw : f v * bracket v ≤ B) (hg : ‖p‖ ≤ G * bracket v) :
    -2 * (∑ i, ‖H (b₁ v i)‖ ^ 2) + 2 * fderiv ℝ (fun x => frameHessian (b₁ x) H) v p +
      2 * fderiv ℝ (fun x => landauQuadratic f x p) v p + 16 * π * f v * ‖p‖ ^ 2 ≤
    -(∑ i, ‖H (b₁ v i)‖ ^ 2) + scoreCost A c B G * (‖p‖ ^ 2 / bracket v) := by
  have hv := bracket_pos v
  have ha := h.upper_pos
  have hc := h.lower_pos
  have hg' := (div_le_iff₀ hv).mpr hg
  have hG := (div_nonneg (norm_nonneg _) hv.le).trans hg'
  have h₁ := half_hessian h H hH hs v p
  have h₂ := (le_abs_self _).trans (h.cubic_control v p)
  have h₃ := ((h.frame_bounds v (b₁ v) (hs v)).1 p).2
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

theorem score_inequality
    (h : Flow S u σ)
    (ht : 0 < t) (hts : t ≤ S)
    (ha : LandauAnisotropicBounds (u t) A c) (v : Velocity)
    (hw : u t v * bracket v ≤ B) (hg : ‖logGradient (u t) v‖ ≤ G * bracket v) :
    scoreOperator (σ t v) (logGradient (u t) v) (fun s => bernsteinX (u s)) t v ≤
      -scoreEnergy (σ t v) (u t) v + scoreCost A c B G * (bernsteinX (u t) v / bracket v) := by
  have hf : ContDiff ℝ ∞ (u t) := smooth_space h.smooth ht
  have hd : Differentiable ℝ (logGradient (u t)) :=
    (smooth_gradient (hf.log fun x => (h.pos t ht.le x).ne')).differentiable (by simp)
  rw [scoreEnergy_eq hd, h.bernsteinX_equation ht hts ha.differentiable]
  exact derivative_terms ha (logHessian (u t) v) (logHessian_symmetric hf (h.pos t ht.le) v)
    (h.factor t ht) v _ hw hg

end Stage

end Landau

end FengWangKac
