import FengWangKac.BoltzmannAppendixProductDecay

/-! # Identification of the horizontal derivatives of the projected velocities -/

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

theorem impulse_motion (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    impulse θ (steerVector ξ (node v z₀)) = -rightJet θ z₀.2 ξ := by
  simp only [impulse,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    longitudinal_eq,lateral_eq,steerVector,steer_node _ _ hx,right_split]
  module

theorem fired_motion (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    fired θ (steerVector ξ (node v z₀)) = leftJet θ z₀.2 ξ := by
  rw [fired,ContinuousLinearMap.add_apply,impulse_motion _ _ _ hx,left_split,sub_eq_add_neg]
  rfl

theorem incoming_motion (ξ : Velocity) (y : RayPoint) :
    incoming (steerVector ξ y) = 0 := sub_self ξ

theorem returned_motion (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    returned θ (steerVector ξ (node v z₀)) = rightJet θ z₀.2 ξ := by
  rw [returned,ContinuousLinearMap.sub_apply,incoming_motion,impulse_motion _ _ _ hx,zero_sub,neg_neg]

theorem shifted_motion (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    shifted θ (steerVector ξ (node v z₀)) = ξ + tan (θ/2) • twist z₀.2 ξ := by
  simp only [shifted,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    observation_eq,lateral_eq,steerVector,steer_node _ _ hx]

def variationVector (x : Spin) (ξ η : Velocity) : RayPoint :=
  (0,0,x.1⁻¹ • curvature x.2 ξ η)

theorem impulse_variation (x : Spin) (θ : ℝ) (ξ η : Velocity) :
    impulse θ (variationVector x ξ η) = acceleration x θ ξ η := by
  simp only [impulse,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    longitudinal_eq,lateral_eq,variationVector,acceleration,smul_zero,zero_add,smul_smul]
  congr 1
  ring

theorem fired_variation (x : Spin) (θ : ℝ) (ξ η : Velocity) :
    fired θ (variationVector x ξ η) = acceleration x θ ξ η := by
  rw [fired,ContinuousLinearMap.add_apply,impulse_variation,observation_eq,variationVector]
  exact zero_add _

theorem returned_variation (x : Spin) (θ : ℝ) (ξ η : Velocity) :
    returned θ (variationVector x ξ η) = -acceleration x θ ξ η := by
  rw [returned,ContinuousLinearMap.sub_apply,impulse_variation,incoming_eq,variationVector]
  simp

theorem baseline_first (hf : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (v ξ : Velocity) (x : Spin) :
    steered (baseline f) ξ (node v x) = f v * f (partner v x) * slope f v ξ := by
  rw [steered,baseline,relative_first hf hp,rayProduct,pairSlope,incoming_motion,map_zero,
    add_zero,incoming_at,observation_at]
  rfl

theorem baseline_second (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (v ξ η : Velocity) (x : Spin) :
    twiceSteered (baseline f) v ξ η x = f v * f (partner v x) * bend f v ξ η := by
  rw [twiceSteered,baseline,relative_second hf hp,relative_first (hf.differentiable (by norm_num)) hp]
  simp only [rayProduct,pairBend,pairSlope,incoming_motion,incoming_at,observation_at,map_zero,
    mul_zero,zero_mul,add_zero]
  simp [observation_eq,incoming_eq,steerVector,sub_self]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
