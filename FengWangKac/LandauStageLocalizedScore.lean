import FengWangKac.LandauStageLowerOrder

/-! # The lower-order inequality with the common anisotropic bound -/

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

private theorem first_weight_algebra {R E X Y c G C D : ℝ}
    (hr : 0 < R) (hc : 0 < c) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 ≤ X) (hx' : X ≤ G ^ 2 * R ^ 2)
    (he : c / R ^ 3 * (Y - 2 * X ^ 2) ≤ 2 * E) :
    -(1 / R ^ 2 * E / 2) + (C + 9 * D) * (X / R ^ 2 + 1) / R ≤
      (-(c / 4) * (Y / R ^ 4) + ((C + 9 * D) * (G ^ 2 + 1) + c / 2 * G ^ 4)) / R := by
  have h₁ : X / R ^ 2 ≤ G ^ 2 := (div_le_iff₀ (by positivity)).mpr hx'
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' 2) hc.le
  have h₃ : -(1 / R ^ 2 * E / 2) ≤ (-(c / 4) * (Y / R ^ 4) + c / 2 * G ^ 4) / R := by
    field_simp at he ⊢
    linarith only [he,h₂]
  have h₄ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right h₁ 1) (by positivity : 0 ≤ C + 9 * D)) hr.le
  exact (add_le_add h₃ h₄).trans_eq (by ring)

/-- The first-order inequality and the common coefficient upper bound,
with constants uniform in the solution and in the time slice. -/
theorem localized_score_of_gaussian {l L G : ℝ} (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) :
    ∃ A > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ S u σ, Flow S u σ →
      ∀ t, 0 < t → t ≤ S → GaussianProfile l L (u t) →
      (∀ w, ‖logGradient (u t) w‖ ≤ G * bracket w) → ∀ v,
      (∀ w, frameQuadratic (σ t v) w ≤ A / bracket v * ‖w‖ ^ 2) ∧
      ∀ D, 0 ≤ D → WeightEstimate 1 A G D (weightedCutoff 1 1) →
      scoreOperator (σ t v) (logGradient (u t) v)
        (fun s x => weightedCutoff 1 1 x * bernsteinX (u s) x) t v ≤
        (-(c / 4) * (hessianRatio (u t) v / bracket v ^ 4) +
          ((C + 9 * D) * (G ^ 2 + 1) + c / 2 * G ^ 4)) / bracket v := by
  obtain ⟨A,hA,c,hc,hq⟩ := landau_anisotropic_of_gaussian hL hl
  let B := L * (exp (l / 2) / (l / 2)) ^ 2
  have hB : 0 < B := by unfold B; positivity
  have hC := scoreCost_pos hA hc hB hG
  refine ⟨A,hA,c,hc,scoreCost A c B G,hC,?_⟩
  intro S u σ h t ht hts hg hs v
  have hf : ContDiff ℝ ∞ (u t) := smooth_space h.smooth ht
  have ha := hq (u t) (fun v => (hg.pos v).le) hg.mass hg.upper
  have he := (ha.frame_bounds v (σ t v) (h.factor t ht v)).1
  have hS := fun w => (he w).2
  refine ⟨hS,?_⟩
  intro D hD hwt
  have hv := bracket_pos v
  have hw : u t v * bracket v ≤ B :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (bracket_ge_one v) (by decide))
      (hg.pos v).le).trans (hg.bernstein_reaction_weight hl hL hf.continuous v)
  have h₁ := score_inequality h ht hts ha v hw (hs v)
  have hg' := smooth_score h.smooth (fun r hr => h.pos r hr.le)
  have hd : Differentiable ℝ (logGradient (u t)) :=
    (smooth_gradient (hf.log fun x => (h.pos t ht.le x).ne')).differentiable (by simp)
  have hX : ContDiff ℝ ∞ (bernsteinX (u t)) := smooth_space (hg'.norm_sq ℝ) ht
  have htX : DifferentiableAt ℝ (fun s => bernsteinX (u s) v) t :=
    ((smooth_at (hg'.norm_sq ℝ) ht v).differentiableAt (by simp)).comp t
      (f := fun s => (s,v)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have h₂ := localized_squares (u := fun s => bernsteinX (u s)) (E := scoreEnergy (σ t v) (u t) v)
    (show ContDiff ℝ ∞ (1 : Velocity → ℝ) from contDiff_const) (v := v)
    zero_lt_one le_rfl hC.le hD hwt hS (hs v) hX htX (scoreEntry (u t))
    (fun j => scoreEntry_diff hd j v) (scoreEntry_sum _) rfl (h₁.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le)))
  have h₃ := scoreEnergy_lower (hf.differentiable (by simp)) hg.pos hd hc (fun p => (he p).1)
  have hx : bernsteinX (u t) v ≤ G ^ 2 * bracket v ^ 2 := by
    simpa only [bernsteinX, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hs v) 2
  exact h₂.trans (first_weight_algebra hv hc hC.le hD (sq_nonneg _) hx h₃)

end Stage

end Landau

end FengWangKac
