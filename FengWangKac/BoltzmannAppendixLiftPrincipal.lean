import FengWangKac.BoltzmannAppendixRotatedBend

/-! # Entropy cancellation and the surviving negative Hessian term -/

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
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

def bendPayment (f : Velocity → ℝ) (C s K : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :=
  shiftRatio f v x θ * shortage f C s K ξ η (raised v x θ) / 2

theorem shifted_height (hw : Weight f c C s A) (v : Velocity) (x : Spin) (θ : ℝ) :
    height C s f (raised v x θ) - height C s f v = -log (shiftRatio f v x θ) := by
  rw [shiftRatio,log_div (hw.pos _).ne' (hw.pos _).ne',height,height]
  ring

theorem lift_entropy (hw : Weight f c C s A) (v : Velocity) (x : Spin) (θ : ℝ) :
    shiftRatio f v x θ - 1 + shiftRatio f v x θ *
      (height C s f (raised v x θ) - height C s f v) ≤ 0 := by
  have hh := ell_nonneg (shift_positive hw v x θ).le one_pos
  rw [ell,div_one] at hh
  rw [shifted_height hw]
  linarith only [hh]

theorem bend_payment_nonneg (hw : Weight f c C s A) (ha : BendTouch f C s K v ξ η)
    (x : Spin) (θ : ℝ) : 0 ≤ bendPayment f C s K v ξ η x θ :=
  div_nonneg (mul_nonneg (shift_positive hw _ _ _).le (ha.shortage_nonneg _)) zero_le_two

theorem lift_principal (hw : Weight f c C s A) (ha : BendTouch f C s K v ξ η)
    (x : Spin) (hθ : FoldAngle θ) :
    liftPrincipal f K v ξ η x θ ≤
      20 * (shiftRatio f v x θ * height C s f (raised v x θ)) * θ^2 -
      bendPayment f C s K v ξ η x θ := by
  have hp := shift_positive hw v x θ
  have hi := mul_le_mul_of_nonneg_left (rotated_bend hw ha (raised v x θ) x hθ) hp.le
  rw [liftPrincipal,ha.contact,mul_div_assoc,sub_div,mul_div_cancel_left₀ _ ha.positive_level.ne',
    bendPayment]
  linarith only [hi,lift_entropy hw v x θ]

theorem lift_principal_gain (hw : Weight f c C s A) (ha : BendTouch f C s K v ξ η)
    (hγ : VerySoft γ) (x : Spin) (hθ : FoldAngle θ)
    (hp : shiftRatio f v x θ ≤ B) (hs : height C s f (raised v x θ) ≤ R^2) :
    gainFactor γ θ * liftPrincipal f K v ξ η x θ ≤
      40 * B * R^2 * θ^2 - bendPayment f C s K v ξ η x θ := by
  have hh := hθ.gain_ge hγ
  have hb := (shift_positive hw _ _ _).trans_le hp
  have hv := hw.positive (raised v x θ)
  refine (mul_le_mul_of_nonneg_left (lift_principal hw ha x hθ) (zero_le_one.trans hh)).trans ?_
  rw [mul_sub]
  refine sub_le_sub ?_ (le_mul_of_one_le_left (bend_payment_nonneg hw ha _ _) hh)
  have hj := mul_le_mul hp hs hv.le hb.le
  have hi := mul_le_mul (hθ.gain_le hγ) hj
    (mul_nonneg (shift_positive hw _ _ _).le hv.le) zero_le_two
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg θ)]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
