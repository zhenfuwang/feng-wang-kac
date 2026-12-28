import FengWangKac.BoltzmannAppendixRadialPayment

/-! # The regular correction and the odd first variation of the shifted test -/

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

def correction (f : Velocity → ℝ) (K : ℝ) (v ξ w : Velocity) :=
  1 + 2*slope f v ξ / K * slope f w ξ

def adjusted (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (x : Spin) (θ : ℝ) :=
  gainFactor γ θ * shiftCore f K v ξ x θ +
    radialCoefficient f γ K v ξ x θ * centeredShift f v x θ +
    (gainFactor γ θ - 1) * correction f K v ξ (partner v x)

theorem correction_bound (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ) (w : Velocity) :
    |correction f K v ξ w| ≤ 3 * grade c C s A v ^ 4 * bracket w := by
  have hk := zero_lt_one.trans_le ha.one
  have hi := grade_one hw v
  have hw' := bracket_ge_one w
  have hg : grade c C s A w ≤ grade c C s A v * bracket w :=
    mul_le_mul_of_nonneg_right (grade_scale hw v) (bracket_pos w).le
  have hs : |slope f w ξ| ≤ √K * (grade c C s A v * bracket w) := by
    refine (eval_bound _ _).trans ?_
    rw [ha.unit,mul_one,mul_comm]
    exact (grade_bound hw ha.cap hk.le w).trans (mul_le_mul_of_nonneg_right hg (sqrt_nonneg _))
  rw [correction]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul]
  have he := mul_le_mul_of_nonneg_left hs (abs_nonneg (2*slope f v ξ / K))
  rw [← mul_assoc] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right (grade_coefficient hw ha)
    (mul_nonneg (grade_pos hw v).le (bracket_pos w).le))
  have hj := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hi (by decide : 2 ≤ 4)) (bracket_pos w).le
  have hl := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 4) hi) hw'
  linarith only [hh,hj,hl]

theorem gain_quadratic (hγ : VerySoft γ) (hθ : FoldAngle θ) :
    |gainFactor γ θ - 1| ≤ 2*θ^2 :=
  (hθ.gain_defect hγ).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hθ.sin_nonneg (Real.sin_le hθ.1.le) _) zero_le_two)

theorem shifted_decomposition (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) (x : Spin) :
    shiftedTest f γ K v ξ θ x = f (partner v x) *
      (adjusted f γ K v ξ x θ + radialCoefficient f γ K v ξ x θ * slope f v (recoil θ x)) := by
  unfold shiftedTest shiftForm baseForm adjusted shiftCore centeredShift correction radialCoefficient
  ring

theorem adjusted_sum {τ : Spin → Spin} (h : Reflection γ τ) (f : Velocity → ℝ)
    (K : ℝ) (v ξ : Velocity) (θ : ℝ) (x : Spin) :
    shiftedTest f γ K v ξ θ x + shiftedTest f γ K v ξ θ (τ x) =
      f (partner v x) * (adjusted f γ K v ξ x θ + adjusted f γ K v ξ (τ x) θ) := by
  have hr : radialCoefficient f γ K v ξ (τ x) θ = radialCoefficient f γ K v ξ x θ := by
    rw [radialCoefficient,radialCoefficient,radialOne,radialOne,h.first,h.radius]
  rw [shifted_decomposition,shifted_decomposition,h.partner_eq,hr,recoil,recoil,h.tangent,
    smul_neg,map_neg]
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
