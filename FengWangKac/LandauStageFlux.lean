import FengWangKac.LandauStageRatio
import FengWangKac.HigherConversion
import FengWangKac.LocalLandauBasic

/-! # Velocity flux bounds up to and including the initial slice -/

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

namespace Run
variable (W : Run Z S)

theorem differentiable (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (W.u t) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact W.density.differentiable
  exact (W.flow.space t ht).differentiable (by simp)

theorem log_smooth (t : ℝ) (ht : 0 < t) : ContDiff ℝ ∞ (logDensity (W.u t)) :=
  (W.flow.regular t ht).log fun x => (W.flow.pos _ ht.le x).ne'

theorem flux : ∃ G H : ℝ, ∀ t ∈ Icc 0 S, FluxBounds (W.u t) G H := by
  obtain ⟨d,hd,L,hL,hp⟩ := W.profile
  obtain ⟨G,hG,hg⟩ := W.gradient
  have hi : 0 ≤ 9*scale a+1 := by have := scale_nonneg a; positivity
  obtain ⟨K,hK,h⟩ := Stage.positive_hessian_ratio_on_intervals hd hL hG.le hi
  have hh := h S W.u W.σ W.flow W.trace (fun r hr _ => hp r hr) hg
  let H := max a.L₂ (√K + G^2)
  have hH : 0 ≤ H := a.hessian_pos.le.trans (le_max_left _ _)
  refine ⟨G,H,fun t ht => ?_⟩
  have he := hg t ht.1 ht.2
  rcases ht.1.eq_or_lt with rfl|ht'
  · exact ⟨hG.le,hH,W.density.gradient_diff,he,fun v =>
      (W.density.hessian_bound v).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (sq_nonneg _))⟩
  have hd' := W.log_smooth t ht'
  have hg' : Differentiable ℝ (logGradient (W.u t)) :=
    (smooth_gradient hd').differentiable (by simp)
  exact ⟨hG.le,hH,hg',he,fun v => (logHessian_bound_of_ratio (W.flow.pos t ht.1)
    (hd'.differentiable (by simp)) hg' (he v) (hh t ht' ht.2 v)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

theorem bounds :
    ∃ d > 0, ∃ L > 0, ∃ G H : ℝ, ∀ t ∈ Icc 0 S,
      GaussianProfile d L (W.u t) ∧ FluxBounds (W.u t) G H ∧ Differentiable ℝ (W.u t) := by
  obtain ⟨d,hd,L,hL,hp⟩ := W.profile
  obtain ⟨G,H,hb⟩ := W.flux
  exact ⟨d,hd,L,hL,G,H,fun t ht => ⟨hp t ht.1,hb t ht,W.differentiable t ht.1⟩⟩

end Run

end Stage

end Landau

end FengWangKac
