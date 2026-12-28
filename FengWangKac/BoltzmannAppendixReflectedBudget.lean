import FengWangKac.BoltzmannAppendixAbsorptionRules

/-! # Integrating the paired angular estimate by reflection and convolution -/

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

def envelope (v : Velocity) (x : Spin) := bracket v^4 * tail 4 (partner v x)

theorem envelope_pos (v : Velocity) (x : Spin) : 0 < envelope v x :=
  mul_pos (pow_pos (bracket_pos v) _) (tail_pos _ _)

theorem envelope_budget (hγ : VerySoft γ) (v : Velocity) :
    Expected (spinLaw γ) (envelope v) (convolutionCost γ * bracket v^2) := by
  have he : allowance v 1 = envelope v := by funext x; simp [allowance,envelope]
  simpa only [he,one_pow,mul_one] using allowance_spin hγ v 1

variable {σ' : Spin → Spin} {P' : ℝ → Spin → ℝ}

theorem reflected_budget [IsFiniteMeasure ρ] (hγ : VerySoft γ)
    (h : Reflection γ σ') (hB : 0 ≤ B) (v : Velocity)
    (hi : Integrable (Function.uncurry P') (ρ.prod (spinLaw γ)))
    (hh : ∀ x : Spin, 0 < x.1 → Integrable (fun θ => P' θ x + P' θ (σ' x)) ρ →
      (∫ θ, P' θ x + P' θ (σ' x) ∂ρ) ≤ B * envelope v x) :
    (∫ θ, ∫ x, P' θ x ∂spinLaw γ ∂ρ) ≤ B * (convolutionCost γ * bracket v^2) := by
  let J := fun x => ∫ θ, P' θ x ∂ρ
  have hj : Integrable J (spinLaw γ) := hi.integral_prod_right
  have hk : Integrable (fun x => J (σ' x)) (spinLaw γ) :=
    h.preserving.integrable_comp_of_integrable hj
  have hn := (envelope_budget hγ v).scale hB
  have hp : ∀ᵐ x ∂spinLaw γ, J x + J (σ' x) ≤ B * envelope v x := by
    filter_upwards [spinLaw_pos γ,hi.prod_left_ae,h.preserving.quasiMeasurePreserving.ae
      hi.prod_left_ae] with x hx hx₁ hx₂
    have h₁ : Integrable (fun θ => P' θ x) ρ := hx₁
    have h₂ : Integrable (fun θ => P' θ (σ' x)) ρ := hx₂
    unfold J
    rw [← integral_add h₁ h₂]
    exact hh x hx (h₁.add h₂)
  have hz := (integral_mono_ae (hj.add hk) hn.integrable hp).trans hn.le
  simp only [Pi.add_apply] at hz
  rw [integral_add hj hk,integral_preserving h.preserving hj.aestronglyMeasurable] at hz
  rw [integral_integral_swap hi]
  change (∫ x, J x ∂spinLaw γ) ≤ _
  exact le_trans (by linarith only [hz] : (∫ x, J x ∂spinLaw γ) ≤
    B * (convolutionCost γ * bracket v^2)/2)
    (half_le_self (mul_nonneg hB (mul_nonneg (convolutionCost_nonneg γ) (sq_nonneg _))))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
