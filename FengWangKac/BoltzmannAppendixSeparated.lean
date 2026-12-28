import FengWangKac.BoltzmannAppendixContactForms

/-! # Derivative values when the relative speed exceeds the comparison scale -/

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

def Separated (v : Velocity) (x : Spin) (K D₀ : ℝ) :=
  spanSize v x ≤ D₀ * √K * x.1

theorem span_one (v : Velocity) (x : Spin) : 1 ≤ spanSize v x :=
  (bracket_ge_one _).trans (span_left _ _)

theorem Separated.inverse (h : Separated v z₀ K D₀) (hk : 0 ≤ K) :
    1 ≤ D₀^2*K*z₀.1^2 := by
  have he := one_le_pow₀ ((span_one v z₀).trans h) (n := 2)
  rwa [mul_pow,mul_pow,sq_sqrt hk] at he

theorem Separated.value (h : Separated v z₀ K D₀) (hg : ScoreSize f (L*√K))
    (hk : 0 ≤ K) (hw : bracket w ≤ spanSize v z₀) :
    ‖slope f w‖ ≤ L*D₀*K*z₀.1 := by
  refine (hg.first w).trans ((mul_le_mul_of_nonneg_left (hw.trans h) hg.nonneg).trans_eq ?_)
  rw [show L*√K*(D₀*√K*z₀.1) = L*D₀*(√K)^2*z₀.1 by ring,sq_sqrt hk]

theorem unit_eval (G : Covector) (hξ : ‖ξ‖ = 1) : |G ξ| ≤ ‖G‖ :=
  (eval_bound G ξ).trans_eq (by rw [hξ,mul_one])

theorem Site.right_bound (h : Site v z₀ θ) (hξ : ‖ξ‖ = 1) : ‖rightJet θ z₀.2 ξ‖ ≤ 1 := by
  refine (rightJet_le h.angle _ _).trans ?_
  rw [hξ,mul_one]
  exact sin_le_one _

theorem Site.gainOne_bound (h : Site v z₀ θ) (hg : ScoreSize f L) (hξ : ‖ξ‖ = 1) :
    |gainOne f v z₀ θ ξ| ≤ 2*L*spanSize v z₀ := by
  rw [gainOne,slopeGain,pairSlope]
  have ha := (eval_bound (slope f (post v z₀ θ)) (leftJet θ z₀.2 ξ)).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((leftJet_le _ _ ξ).trans_eq hξ))
  have hb := (eval_bound (slope f (other v z₀ θ)) (rightJet θ z₀.2 ξ)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (h.right_bound hξ))
  have hx := (hg.first _).trans (mul_le_mul_of_nonneg_left h.post_le hg.nonneg)
  have hy := (hg.first _).trans (mul_le_mul_of_nonneg_left h.other_le hg.nonneg)
  exact (abs_add_le _ _).trans ((add_le_add (ha.trans hx) (hb.trans hy)).trans_eq (by ring))

theorem Site.pair_difference (h : Site v z₀ θ) (hg : ScoreSize f L) :
    ‖slope f (post v z₀ θ) - slope f (other v z₀ θ)‖ ≤ 2*L*spanSize v z₀ := by
  have hx := (hg.first _).trans (mul_le_mul_of_nonneg_left h.post_le hg.nonneg)
  have hy := (hg.first _).trans (mul_le_mul_of_nonneg_left h.other_le hg.nonneg)
  exact (norm_sub_le (slope f (post v z₀ θ)) (slope f (other v z₀ θ))).trans
    ((add_le_add hx hy).trans_eq (by ring))

theorem Separated.twice (h : Separated v z₀ K D₀) (hk : 0 ≤ K) (hl : 0 ≤ L) :
    2*(L*√K)*spanSize v z₀ ≤ 2*(L*D₀)*K*z₀.1 := by
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(L*√K))).trans_eq ?_
  rw [show 2*(L*√K)*(D₀*√K*z₀.1) = 2*(L*D₀)*(√K)^2*z₀.1 by ring,sq_sqrt hk]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
