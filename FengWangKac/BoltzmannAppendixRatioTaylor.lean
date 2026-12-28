import FengWangKac.BoltzmannAppendixRatioChange

/-! # Quadratic cancellation of the product increment at coincident velocities -/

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

def linearChange (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  (slope f v - slope f (partner v x)) (kick θ x)

theorem Site.linear_bound (h : Site v z₀ θ) (hw : Weight f c C s A) (hg : LogControl f L) :
    |linearChange f v z₀ θ| ≤ L * spanSize v z₀^2 * z₀.1 * ‖kick θ z₀‖ := by
  have he := score_variation hw hg (span_left v z₀) (span_right _ _)
  rw [h.distance] at he
  exact (eval_bound _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem Site.change_remainder (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hg : LogControl f L) :
    |changeLog f v z₀ θ - linearChange f v z₀ θ| ≤ 2 * L * spanSize v z₀^2 * ‖kick θ z₀‖^2 := by
  have ha := score_remainder hw hg h.post_le (span_left _ _)
  have hb := score_remainder hw hg h.other_le (span_right _ _)
  rw [post,add_sub_cancel_left] at ha
  rw [other,sub_right_comm (partner v z₀),sub_self,zero_sub,norm_neg,map_neg] at hb
  rw [changeLog,linearChange,ContinuousLinearMap.sub_apply,post,other]
  refine le_trans ?_ (((abs_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring))
  exact le_of_eq (congrArg abs (by ring))

theorem Site.quadratic_change (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hg : LogControl f L) :
    |changeLog f v z₀ θ| ≤ 3 * L * spanSize v z₀^2 * z₀.1^2 := by
  have hl := hg.nonneg
  have hr := h.radius
  have he := (abs_sub_abs_le_abs_sub _ _).trans (h.change_remainder hw hg)
  have h₁ := (h.linear_bound hw hg).trans
    (mul_le_mul_of_nonneg_left h.narrow (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.narrow 2)
    (by positivity : 0 ≤ 2*L*spanSize v z₀^2)
  linarith only [he,h₁,h₂]

theorem Site.ratio_remainder (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hs : ScoreSize f L) (hg : LogControl f K)
    (h₀ : f (partner v z₀) ≤ M) (h₁ : ratio f v z₀ θ ≤ M) :
    |ratio f v z₀ θ - f (partner v z₀) - f (partner v z₀) * linearChange f v z₀ θ| ≤
      M * (4*L^2 + 2*K) * spanSize v z₀^2 * ‖kick θ z₀‖^2 := by
  have hm := (hw.pos _).le.trans h₀
  have he := (change_error hw h₀ h₁).2
  have ha := pow_le_pow_left₀ (abs_nonneg _) (h.change_bound hs) 2
  rw [sq_abs] at ha
  have hb := mul_le_mul (show |f (partner v z₀)| ≤ M by
      rw [abs_of_pos (hw.pos _)]
      exact h₀) (h.change_remainder hw hg) (abs_nonneg _) hm
  rw [← abs_mul] at hb
  have hc := (abs_add_le _ _).trans
    (add_le_add (he.trans (mul_le_mul_of_nonneg_left ha hm)) hb)
  refine le_trans ?_ (hc.trans_eq (by ring))
  exact le_of_eq (congrArg abs (by ring))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
