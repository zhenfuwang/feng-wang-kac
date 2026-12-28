import FengWangKac.LandauStageLocalizedScore

/-! # The weighted second-order inequality on a restricted trajectory -/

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

theorem hessian_inequality_of_gaussian {l L G : ℝ} (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) :
    ∃ C > (0 : ℝ), ∀ S u σ, Flow S u σ →
      ∀ t, 0 < t → t ≤ S → GaussianProfile l L (u t) →
      (∀ w, ‖logGradient (u t) w‖ ≤ G * bracket w) → ∀ v,
      higherOperator (σ t v) (8 * π * u t v)
        (fun s x => hessianSquare (u s) x / u s x) t v ≤
        -(secondDissipation (σ t v) (u t) v / u t v) +
        C * (hessianSquare (u t) v / u t v / bracket v + bracket v ^ 3 * u t v) := by
  obtain ⟨A,hA,B,hB,c,hc,hb⟩ := higher_bounds_of_gaussian hl hL hG
  refine ⟨Higher.cost (Higher.factor A B G) c,Higher.cost_pos (Higher.factor_pos hA hB hG) hc,?_⟩
  intro S u σ h t ht hts hg hs v
  have hf := (h.space t ht).differentiable (by simp)
  exact h.hessian_inequality ht hts (hb _ _ hf hg hs (h.factor t ht)) v

theorem localized_hessian_of_gaussian {l L G : ℝ} (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) :
    ∃ C > (0 : ℝ), ∀ S u σ, Flow S u σ →
      ∀ t, 0 < t → t ≤ S → GaussianProfile l L (u t) →
      (∀ w, ‖logGradient (u t) w‖ ≤ G * bracket w) → ∀ v,
      ∀ (χ : Velocity → ℝ) (A D : ℝ), ContDiff ℝ ∞ χ → 0 < χ v → χ v ≤ 1 → 0 ≤ D →
      WeightEstimate 2 A G D (weightedCutoff 2 χ) →
      (∀ w, frameQuadratic (σ t v) w ≤ A / bracket v * ‖w‖ ^ 2) →
      scoreOperator (σ t v) (logGradient (u t) v)
        (fun s x => weightedCutoff 2 χ x * hessianRatio (u s) x) t v ≤
        -(weightedCutoff 2 χ v * hessianEnergy (σ t v) (u t) v / 2) +
        (C + 9 * D) * (hessianRatio (u t) v / bracket v ^ 4 + 1) / bracket v := by
  obtain ⟨C,hC,hb⟩ := hessian_inequality_of_gaussian hl hL hG
  refine ⟨C,hC,?_⟩
  intro S u σ h t ht hts hg hs v χ A D hχ hw hw' hD hwt hS
  have hf : ContDiff ℝ ∞ (u t) := smooth_space h.smooth ht
  have h₁ := h.ratio_inequality ht hts hg.pos (hb S u σ h t ht hts hg hs v)
  have h₂ : DifferentiableAt ℝ (fun s => hessianRatio (u s) v) t :=
    (square_time h.smooth ht v).div ((h.time t ht v).pow 2) (pow_ne_zero _ (hg.pos v).ne')
  refine localized_squares (u := fun s => hessianRatio (u s)) hχ hw hw' hC.le hD hwt hS (hs v)
    (ratio_smooth hf hg.pos) h₂ (hessianEntry (u t))
    (fun k => (entry_smooth hf hg.pos k).differentiable (by simp) v) (ratio_eq _) rfl ?_
  have hv := bracket_pos v
  rwa [show bracket v ^ (2 * 2) / bracket v = bracket v ^ 3 by
    norm_num; field_simp]

end Stage

end Landau

end FengWangKac
