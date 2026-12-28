import FengWangKac.BoltzmannAppendixScoreSize

/-! # Linear collision increments with constants independent of the Hessian -/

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

def changeLog (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  log (f (post v x θ)) - log (f v) + (log (f (other v x θ)) - log (f (partner v x)))

theorem ratio_eq (hw : Weight f c C s A) (v : Velocity) (x : Spin) (θ : ℝ) :
    ratio f v x θ = f (partner v x) * exp (changeLog f v x θ) := by
  rw [changeLog,exp_add,exp_sub,exp_sub,exp_log (hw.pos _),exp_log (hw.pos _),
    exp_log (hw.pos _),exp_log (hw.pos _),ratio,gainRatio]
  have he := hw.pos (partner v x)
  have hv := hw.pos v
  field_simp

theorem span_left (v : Velocity) (x : Spin) : bracket v ≤ spanSize v x :=
  le_add_of_nonneg_right (bracket_pos _).le

theorem span_right (v : Velocity) (x : Spin) : bracket (partner v x) ≤ spanSize v x :=
  le_add_of_nonneg_left (bracket_pos _).le

theorem Site.narrow (h : Site v z₀ θ) : ‖kick θ z₀‖ ≤ z₀.1 := by
  rw [kick_norm,abs_of_pos h.radius]
  exact mul_le_of_le_one_left h.radius.le (abs_sin_le_one _)

theorem Site.change_bound (h : Site v z₀ θ) (hg : ScoreSize f L) :
    |changeLog f v z₀ θ| ≤ 2*L*spanSize v z₀*‖kick θ z₀‖ := by
  have ha := hg.increment h.post_le (span_left _ _)
  have hb := hg.increment h.other_le (span_right _ _)
  rw [post,add_sub_cancel_left] at ha
  rw [other,sub_right_comm,sub_self,zero_sub,norm_neg] at hb
  unfold changeLog
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem exp_sandwich {x y : ℝ} (hy : 0 ≤ y) :
    y*x ≤ y*exp x - y ∧ y*exp x - y ≤ y*exp x*x := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp x) hy]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (mul_nonneg hy (exp_pos x).le)
  rw [mul_assoc y (exp x) (exp (-x)),← exp_add,add_neg_cancel,exp_zero,mul_one] at h
  linarith only [h]

theorem ratio_error {x y m : ℝ} (hy : 0 ≤ y) (h₀ : y ≤ m) (h₁ : y*exp x ≤ m) :
    |y*exp x - y| ≤ m*|x| ∧ |y*exp x - y - y*x| ≤ m*x^2 := by
  obtain ⟨ha,hb⟩ := exp_sandwich (x := x) hy
  have h : |y*exp x - y| ≤ m*|x| := by
    rw [abs_le]
    constructor
    · have he := mul_le_mul_of_nonneg_right h₀ (abs_nonneg x)
      linarith only [ha,he,mul_le_mul_of_nonneg_left (neg_le_abs x) hy]
    exact hb.trans ((mul_le_mul_of_nonneg_left (le_abs_self x)
      (mul_nonneg hy (exp_pos _).le)).trans (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)))
  refine ⟨h,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  have he := mul_le_mul_of_nonneg_right h (abs_nonneg x)
  rw [← abs_mul,mul_assoc m,← sq,sq_abs] at he
  linarith only [hb,(le_abs_self _).trans he]

theorem change_error (hw : Weight f c C s A) (h₀ : f (partner v z₀) ≤ M)
    (h₁ : ratio f v z₀ θ ≤ M) :
    |ratio f v z₀ θ - f (partner v z₀)| ≤ M*|changeLog f v z₀ θ| ∧
    |ratio f v z₀ θ - f (partner v z₀) - f (partner v z₀) * changeLog f v z₀ θ| ≤
      M*changeLog f v z₀ θ^2 := by
  rw [ratio_eq hw] at h₁ ⊢
  exact ratio_error (hw.pos _).le h₀ h₁

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
