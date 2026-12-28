import FengWangKac.BoltzmannAppendixSeparateBudget

/-! # Linear cancellations in the post-collisional gradient and the radial defect -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

theorem Site.score_pair (h : Site v z₀ θ) (hw : Weight f c C s A) (hg : LogControl f L) :
    ‖slope f (post v z₀ θ) - slope f (other v z₀ θ)‖ ≤ L * spanSize v z₀^2 * z₀.1 := by
  simpa only [h.after_distance] using score_variation hw hg h.post_le h.other_le

theorem Site.score_shift (h : Site v z₀ θ) (hw : Weight f c C s A) (hg : LogControl f L) :
    ‖slope f (post v z₀ θ) - slope f v‖ ≤ L * spanSize v z₀^2 * ‖kick θ z₀‖ := by
  simpa only [post,add_sub_cancel_left] using score_variation hw hg h.post_le (span_left _ _)

theorem Site.gainOne_sub_bound (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hg : LogControl f L) (hξ : ‖ξ‖ = 1) :
    |gainOne f v z₀ θ ξ - slope f v ξ| ≤ 2*L * spanSize v z₀^2 * z₀.1 := by
  have hl := hg.nonneg
  have ha := (unit_eval _ hξ).trans ((h.score_shift hw hg).trans
    (mul_le_mul_of_nonneg_left h.narrow (by positivity)))
  have he := h.score_pair hw hg
  rw [norm_sub_rev] at he
  have hb := (eval_bound _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (h.right_bound hξ)).trans he)
  rw [gainOne_sub]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem Site.acceleration_cancel (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hg : LogControl f L) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |transportError f v z₀ θ ξ η| ≤ L * spanSize v z₀^2 := by
  have he := h.score_pair hw hg
  have he' := acceleration_bound h.radius h.angle hξ hη
  refine (eval_bound _ _).trans ((mul_le_mul he he' (norm_nonneg _)
    ((norm_nonneg _).trans he)).trans_eq ?_)
  have hr := h.radius
  field_simp

theorem FaintRegion.defect_first (hf : FaintRegion f C s v z₀ θ) (h : Site v z₀ θ)
    (hw : Weight f c C s A) (hg : ScoreSize f L) :
    |defect f v z₀ θ| ≤ faint C s (partner v z₀) * (2*L*spanSize v z₀) * z₀.1 := by
  have hl := hg.nonneg
  have hp := span_pos v z₀
  rw [mul_assoc (faint _ _ _)]
  exact (change_error hw (below_faint hw _) hf.gain).1.trans
    (mul_le_mul_of_nonneg_left ((h.change_bound hg).trans
      (mul_le_mul_of_nonneg_left h.narrow (by positivity))) (faint_pos _ _ _).le)

theorem FaintRegion.defect_second (hf : FaintRegion f C s v z₀ θ) (h : Site v z₀ θ)
    (hw : Weight f c C s A) (hg : LogControl f L) :
    |defect f v z₀ θ| ≤ 3*L * smallMass C s v z₀ * z₀.1^2 := by
  exact (change_error hw (below_faint hw _) hf.gain).1.trans
    ((mul_le_mul_of_nonneg_left (h.quadratic_change hw hg) (faint_pos _ _ _).le).trans_eq
      (by unfold smallMass; ring))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
