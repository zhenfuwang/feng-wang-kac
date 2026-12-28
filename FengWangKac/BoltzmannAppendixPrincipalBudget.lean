import FengWangKac.BoltzmannAppendixSaving

/-! # Far-angle budget on a bounded velocity cone for an arbitrary additive error -/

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

def ratio (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  gainRatio f v (post v x θ) (other v x θ)

def principalCost (c C s A D₀ ζ M : ℝ) :=
  exp (level C s + M) * coneCost c C s A D₀ ζ ^ 2

theorem principalCost_nonneg (c C s A D₀ ζ M : ℝ) :
    0 ≤ principalCost c C s A D₀ ζ M := mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem Site.principal (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hz : 0 < ζ) (hr : Far ζ θ v) (hd : spanSize v z₀ ≤ D₀*bracket v)
    (M : ℝ) (hy : α ≤ 1 + level C s - log (ratio f v z₀ θ) - siteSaving f C s v z₀ θ) :
    ratio f v z₀ θ * (α+M) ≤ principalCost c C s A D₀ ζ M * allowance v θ z₀ := by
  have hp : 0 < ratio f v z₀ θ := gainRatio_pos hw _ _ _
  refine (exponential_envelope (D := M) hp hy).trans ?_
  have he := pow_le_pow_left₀ (sq_nonneg _) (h.cone hw hz hr hd) 2
  rw [mul_pow,mul_pow,← exp_nat_mul,show (↑(2:ℕ) : ℝ)*(siteSaving f C s v z₀ θ / 2) =
    siteSaving f C s v z₀ θ by push_cast;ring] at he
  rw [exp_sub,principalCost,allowance,tail,← mul_assoc,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (exp_pos _) (pow_pos (bracket_pos _) _)]
  linarith only [mul_le_mul_of_nonneg_left he (exp_pos (level C s + M)).le]

theorem Site.first_cone (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hz : 0 < ζ) (hr : Far ζ θ v) (hd : spanSize v z₀ ≤ D₀*bracket v)
    (ha : SlopeTouch f C s K v ξ) (M : ℝ) :
    ratio f v z₀ θ * (firstBracket f K θ z₀.2 v (post v z₀ θ) (other v z₀ θ) ξ + M) ≤
      principalCost c C s A D₀ ζ M * allowance v θ z₀ :=
  h.principal hw hz hr hd M (first_principal hw ha h.angle _ _ _)

theorem Site.second_cone (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hz : 0 < ζ) (hr : Far ζ θ v) (hd : spanSize v z₀ ≤ D₀*bracket v)
    (ha : BendTouch f C s K v ξ η) (M : ℝ) :
    ratio f v z₀ θ * (secondBracket f K θ z₀.2 v (post v z₀ θ) (other v z₀ θ) ξ η + M) ≤
      principalCost c C s A D₀ ζ M * allowance v θ z₀ :=
  h.principal hw hz hr hd M (second_principal hw ha h.angle _ _ _)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
