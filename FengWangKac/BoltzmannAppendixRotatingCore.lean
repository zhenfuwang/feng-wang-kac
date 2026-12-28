import FengWangKac.BoltzmannAppendixEntropyPayment

/-! # Absorbing the transverse gradient correction without a Hessian bound -/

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

def shiftCore (f : Velocity → ℝ) (K : ℝ) (v ξ : Velocity) (x : Spin) (θ : ℝ) :=
  (shiftRatio f v x θ - 1) + 2*slope f v ξ / K *
    (shiftRatio f v x θ * (slope f (raised v x θ) ξ - slope f v ξ + shiftTurn f v ξ x θ))

def shiftPayment (f : Velocity → ℝ) (K : ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  payment (shiftRatio f v x θ) (shiftGap f K v x θ)

def shiftCost (f : Velocity → ℝ) (K R : ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  surcharge R (shiftRatio f v x θ) (shiftGap f K v x θ)

theorem core_scalar {p d g y z : ℝ} (hp : 0 < p)
    (hc : g*y ≤ -log p - d^2) (hr : g*z ≤ 4*R*θ*d)
    (ht : (4*R*θ)^2 ≤ 1/8) :
    (p-1) + g*(p*(y+z)) ≤ 32*R^2*θ^2 - payment p d := by
  have hs := ratio_square hp.le ht d
  have hl := ell_nonneg hp.le one_pos
  unfold payment ell at *
  simp only [div_one] at *
  linarith only [mul_le_mul_of_nonneg_left hc hp.le,mul_le_mul_of_nonneg_left hr hp.le,
    hs,hl,mul_nonneg hp.le (sq_nonneg d)]

theorem turn_product (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ)
    (x : Spin) (hθ : FoldAngle θ) :
    2*slope f v ξ / K * shiftTurn f v ξ x θ ≤
      4*grade c C s A v*θ*shiftGap f K v x θ := by
  have hd : 0 ≤ shiftGap f K v x θ := by unfold shiftGap scoreGap; positivity
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (turn_bound ha x hθ) (abs_nonneg _)).trans ?_
  have hh := mul_le_mul_of_nonneg_right (grade_coefficient hw ha)
    (mul_nonneg (mul_nonneg zero_le_two hθ.1.le) hd)
  linarith only [hh]

theorem core_bound (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ)
    (hγ : VerySoft γ) (x : Spin) (hθ : FoldAngle θ)
    (ht : θ * grade c C s A v ^ 2 ≤ 1/1024) :
    gainFactor γ θ * shiftCore f K v ξ x θ ≤
      64 * grade c C s A v ^ 4 * θ^2 - shiftPayment f K v x θ := by
  have hp := shift_positive hw v x θ
  have hr := grade_one hw v
  have hR := grade_pos hw v
  have h₁ := mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) hθ.1.le
  have h₂ : (4*grade c C s A v*θ)^2 ≤ 1/8 := by
    have hs := hθ.1
    exact (pow_le_pow_left₀ (by positivity)
      (by linarith only [h₁,ht] : 4*grade c C s A v*θ ≤ 1/4) 2).trans (by norm_num)
  have hg := hθ.gain_ge hγ
  have he : shiftCore f K v ξ x θ ≤ 32*grade c C s A v^2*θ^2 - shiftPayment f K v x θ :=
    core_scalar hp (score_damping hw ha (raised v x θ)) (turn_product hw ha x hθ) h₂
  refine (mul_le_mul_of_nonneg_left he (zero_le_one.trans hg)).trans ?_
  rw [mul_sub]
  refine sub_le_sub ?_ (le_mul_of_one_le_left (payment_nonneg hp.le _) hg)
  refine (mul_le_mul_of_nonneg_right (hθ.gain_le hγ) (by positivity)).trans ?_
  have hh := pow_le_pow_right₀ hr (by decide : 2 ≤ 4)
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg θ)]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
