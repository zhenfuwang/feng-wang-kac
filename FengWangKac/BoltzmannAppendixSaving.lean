import FengWangKac.BoltzmannAppendixImpactSite

/-! # Conversion of the angular saving to a polynomial partner weight -/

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
variable {D₀' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀₀ D₀₁ D₀₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}

def siteSaving (f : Velocity → ℝ) (C s : ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  saving f C s θ (post v x θ) (other v x θ)

theorem Site.saving_control (h : Site v z₀ θ) (hw : Weight f c C s A) :
    s * bracket (partner v z₀)^2 ≤ 4 * siteSaving f C s v z₀ θ +
      (2*s + 16*heightCost c C s A) * θ^2 * spanSize v z₀ ^ 2 := by
  let a := post v z₀ θ
  let b := other v z₀ θ
  have hs := hw.bounds.decay
  have he := pow_le_pow_left₀ (bracket_pos _).le h.partner_le 2
  have h₁ : bracket (partner v z₀)^2 ≤ 2 * θ^2 * spanSize v z₀^2 + 2 * bracket b^2 := by
    linarith only [he,sq_nonneg (θ*spanSize v z₀ - bracket b)]
  have h₂ : (3/4-θ^2)*height C s f b - 4*θ^2 * height C s f a ≤
      siteSaving f C s v z₀ θ := le_max_right _ _
  have h₃ : height C s f a + height C s f b ≤ heightCost c C s A * spanSize v z₀^2 := by
    exact (add_le_add (hw.upper a) (hw.upper b)).trans <| by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left h.squares hw.cost.le
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg θ)
  have h₅ := mul_nonneg (sq_nonneg θ) (hw.positive b).le
  linarith only [mul_le_mul_of_nonneg_left h₁ hs.le,h₂,h₄,h₅,hw.coercive b,hw.positive b]

/-- Angles beyond the grazing interval. -/
def Far (ζ θ : ℝ) (v : Velocity) : Prop := ζ < θ * bracket v^2

def coneCost (c C s A D₀ ζ : ℝ) :=
  (8/ζ + (2*s+16*heightCost c C s A)*(π/2)*D₀^2)/s

theorem Site.cone (h : Site v z₀ θ) (hw : Weight f c C s A)
    (hz : 0 < ζ) (hr : Far ζ θ v) (hd : spanSize v z₀ ≤ D₀*bracket v) :
    bracket (partner v z₀)^2 ≤ coneCost c C s A D₀ ζ *
      (θ * bracket v^2) * exp (siteSaving f C s v z₀ θ / 2) := by
  let d := siteSaving f C s v z₀ θ
  have hs := hw.bounds.decay
  have hc := hw.cost
  have ht := h.angle.1
  have hv := bracket_pos v
  have hn : 0 ≤ d := saving_nonneg _ _ _ _ _ _
  have he : 1 ≤ exp (d/2) := one_le_exp_iff.mpr (by positivity)
  have hx : 4*d ≤ 8/ζ * (θ*bracket v^2) * exp (d/2) := by
    have hi := mul_le_mul_of_nonneg_left (show ζ ≤ θ*bracket v^2 from hr.le)
      (by positivity : 0 ≤ 8/ζ)
    rw [div_mul_cancel₀ _ hz.ne'] at hi
    linarith only [Real.add_one_le_exp (d/2),mul_le_mul_of_nonneg_right hi (exp_pos (d/2)).le]
  have hy : θ^2 * spanSize v z₀^2 ≤ (π/2)*D₀^2 * (θ*bracket v^2) * exp (d/2) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) he)
    have hθ := h.angle.2
    have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (span_pos _ _).le hd 2) (sq_nonneg θ)
    linarith only [hi,mul_le_mul_of_nonneg_right hθ (by positivity : 0 ≤ D₀^2*θ*bracket v^2)]
  rw [coneCost,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm _ s]
  refine (h.saving_control hw).trans ?_
  linarith only [hx,mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2*s+16*heightCost c C s A)]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
