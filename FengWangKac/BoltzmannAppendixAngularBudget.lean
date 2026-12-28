import FengWangKac.BoltzmannAppendixConvolution
import FengWangKac.BoltzmannAppendixTailSquare

/-! # Integrating fourth-order angular error bounds at the quadratic velocity scale -/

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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

def allowance (v : Velocity) (θ : ℝ) (x : Spin) :=
  bracket v^4 * θ^2 * tail 4 (partner v x)

theorem allowance_nonneg (v : Velocity) (θ : ℝ) (x : Spin) : 0 ≤ allowance v θ x :=
  mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (tail_pos _ _).le

theorem allowance_spin (hγ : VerySoft γ) (v : Velocity) (θ : ℝ) :
    Expected (spinLaw γ) (allowance v θ) (convolutionCost γ * bracket v^2 * θ^2) := by
  have he := (convolution hγ v).scale (show 0 ≤ bracket v^2 * θ^2 by positivity)
  convert he using 1
  · funext x
    unfold allowance
    ring
  ring

def allowanceCost (b : Angular) (γ : ℝ) := convolutionCost γ * ((π/2)^2*b.betaTwo)

theorem allowanceCost_nonneg (b : Angular) (γ : ℝ) : 0 ≤ allowanceCost b γ :=
  mul_nonneg (convolutionCost_nonneg _) (mul_nonneg (sq_nonneg _) b.second_pos.le)

theorem angular_budget (hb : b.Folded) (hν : 0 < ν₀) (he : 0 < ε)
    (hk : 0 ≤ K) (γ : ℝ) (v : Velocity) :
    Expected (angleMeasure (tilted b (π/2) hν he))
      (fun θ => K * (convolutionCost γ * bracket v^2 * θ^2))
      (K * allowanceCost b γ * bracket v^2) := by
  rw [tilted_angles]
  refine (((angle_second hb hν he (π/2)).scale (mul_nonneg
    (convolutionCost_nonneg γ) (sq_nonneg (bracket v)))).scale hk).trans ?_
  unfold allowanceCost
  exact le_of_eq (by ring)

/-- A one-sided bound suffices once integrability at fixed cutoff is known. -/
theorem spin_budget {P : Spin → ℝ} (hγ : VerySoft γ) (hk : 0 ≤ K)
    (hi : Integrable P (spinLaw γ)) (hp : ∀ᵐ x ∂spinLaw γ, P x ≤ K * allowance v θ x) :
    (∫ x, P x ∂spinLaw γ) ≤ K * (convolutionCost γ * bracket v^2 * θ^2) := by
  have h := (allowance_spin hγ v θ).scale hk
  exact (integral_mono_ae hi h.integrable hp).trans h.le

theorem far_budget {P : ℝ → Spin → ℝ} (hb : b.Folded) (hγ : VerySoft γ)
    (hν : 0 < ν₀) (he : 0 < ε) (hk : 0 ≤ K)
    (hi : Integrable (fun θ => ∫ x, P θ x ∂spinLaw γ)
      (angleMeasure (tilted b (π/2) hν he)))
    (hj : ∀ θ, FoldAngle θ → Integrable (P θ) (spinLaw γ))
    (hp : ∀ θ, FoldAngle θ → r < θ → ∀ x : Spin, 0 < x.1 → P θ x ≤ K * allowance v θ x) :
    (∫ θ in Ioi r, ∫ x, P θ x ∂spinLaw γ ∂angleMeasure (tilted b (π/2) hν he)) ≤
      K * allowanceCost b γ * bracket v^2 := by
  have ha := angular_budget hb hν he hk γ v
  rw [← integral_indicator measurableSet_Ioi]
  refine (integral_mono_ae (hi.indicator measurableSet_Ioi) ha.integrable ?_).trans ha.le
  have hr : angleMeasure (tilted b (π/2) hν he) ≤ angleMeasure b := by
    rw [tilted_angles]
    exact regularAngles_le hν he b _
  filter_upwards [angular_range hb hr] with θ hθ
  by_cases ht : θ ∈ Ioi r
  · rw [indicator_of_mem ht]
    exact spin_budget hγ hk (hj θ hθ) ((spinLaw_pos γ).mono fun x hx => hp θ hθ ht x hx)
  rw [indicator_of_notMem ht]
  have hc := convolutionCost_nonneg γ
  positivity

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
