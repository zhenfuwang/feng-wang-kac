import FengWangKac.BoltzmannAppendixLiftErrors

/-! # Absorption of the directional row charge by the retained half deficit -/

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

def pathPayment (f : Velocity → ℝ) (C s K B R : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :=
  bendPayment f C s K v ξ η x θ + 48 * B * R^4 * θ^2

namespace LiftBounds

theorem row_payment (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (ht : θ ∈ Ioc 0 r) (a : ℝ) :
    a * (24 * (shiftRatio f v z₀ θ * rowGap f C s K ξ η (raised v z₀ θ))) ≤
      bendPayment f C s K v ξ η z₀ θ + 576 * B * R^2 * a^2 := by
  have hu := Ioc_subset_Icc_self ht
  have hp := shift_positive hw v z₀ θ
  have hs := hw.positive (raised v z₀ θ)
  have he := mul_le_mul_of_nonneg_left
    (gap_young hs.le (ha.shortage_nonneg (raised v z₀ θ)) (24*a)) hp.le
  have hh := mul_le_mul (h.ratio θ hu) (h.pathHeight θ hu) hs.le h.B_pos.le
  unfold bendPayment rowGap
  linarith only [he,mul_le_mul_of_nonneg_right hh (sq_nonneg a)]

theorem charge_payment (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (ht : θ ∈ Ioc 0 r) (ha' : 0 ≤ a) :
    a * (24 * rowCharge f C s K B R v ξ η z₀ θ) ≤
      pathPayment f C s K B R v ξ η z₀ θ + liftBudget B R * a^2 := by
  have hr := h.positive
  have hb := h.B_pos
  have ht' := ht.1
  have he := h.row_payment hw ha ht a
  have h₁ := mul_le_mul_of_nonneg_right h.speed (by positivity : 0 ≤ a*B*R^3*θ)
  have h₂ := mul_nonneg (sq_nonneg (a-θ)) (by positivity : 0 ≤ B*R^4)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4))
    (by positivity : 0 ≤ B*a^2)
  unfold pathPayment liftBudget rowCharge
  linarith only [he,h₁,h₂,h₃,show 0 ≤ B*R^4*a^2 by positivity]

theorem path_bound (h : LiftBounds f C s v z₀ r R B) (hw : Weight f c C s A)
    (ha : BendTouch f C s K v ξ η) (hγ : VerySoft γ) (ht : θ ∈ Ioc 0 r) :
    liftedTest f γ K v ξ η z₀ θ ≤ liftBudget B R * θ^2 +
      arcIntegral (fun t => 24*rowCharge f C s K B R v ξ η z₀ t) θ -
      pathPayment f C s K B R v ξ η z₀ θ := by
  have hb := h.B_pos
  refine (h.full_error hw ha hγ ht).trans ?_
  unfold arcIntegral pathPayment liftBudget
  rw [integral_const_mul]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4))
    (by positivity : 0 ≤ B*θ^2)
  linarith only [he,show 0 ≤ B*R^4*θ^2 by positivity]

end LiftBounds

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
