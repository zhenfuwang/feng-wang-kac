import FengWangKac.BoltzmannAppendixBalancedDomination

/-! # Removal of all odd first variations in the lifted Hessian -/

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

def scoreChange (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) : Covector :=
  shiftedScore f v x θ - slope f v

def scoreRemainder (f : Velocity → ℝ) (v η : Velocity) (x : Spin) (θ : ℝ) :=
  scoreChange f v x θ η - bend f v (recoil θ x) η

def liftedRemainder (f : Velocity → ℝ) (v η : Velocity) (x : Spin) (θ : ℝ) :=
  scoreRemainder f v η x θ + scoreChange f v x θ (rotation x θ η)

def centeredLift (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :=
  liftPrincipal f K v ξ η x θ +
    (scoreChange f v x θ (liftDrift x θ ξ η) +
      radialOne γ x ξ * liftedRemainder f v η x θ +
      radialOne γ x η * liftedRemainder f v ξ x θ +
      radialTwo γ x ξ η * centeredShift f v x θ) / K

def oddLift (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :=
  (slope f v (liftDrift x θ ξ η) +
    radialOne γ x ξ * (bend f v (recoil θ x) η + slope f v (rotation x θ η)) +
    radialOne γ x η * (bend f v (recoil θ x) ξ + slope f v (rotation x θ ξ)) +
    radialTwo γ x ξ η * slope f v (recoil θ x)) / K

def liftedTest (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :=
  gainFactor γ θ * centeredLift f γ K v ξ η x θ +
    (gainFactor γ θ - 1) * liftBase f K v ξ η (partner v x)

theorem raw_center (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :
    rawLift f γ K v ξ η x θ = centeredLift f γ K v ξ η x θ + oddLift f γ K v ξ η x θ := by
  simp only [rawLift,centeredLift,oddLift,liftedRemainder,scoreRemainder,scoreChange,
    ContinuousLinearMap.sub_apply,centeredShift,lift,map_add]
  ring

theorem odd_opposite (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :
    oddLift f γ K v ξ η x (-θ) = -oddLift f γ K v ξ η x θ := by
  simp only [oddLift,liftDrift,rotation,recoil,neg_div,tan_neg,neg_smul,map_neg,
    ContinuousLinearMap.neg_apply]
  ring

theorem lifted_mean (hw : Weight f c C s A) (γ K : ℝ) (v ξ η : Velocity) (θ : ℝ)
    (hx : 0 < z₀.1) :
    balancedTest f γ K v ξ η θ z₀ = f (partner v z₀)/2 *
      (liftedTest f γ K v ξ η z₀ θ + liftedTest f γ K v ξ η z₀ (-θ)) := by
  have hg : gainFactor γ (-θ) = gainFactor γ θ := by rw [gainFactor,gainFactor,neg_div,cos_neg]
  rw [balanced_formula hw _ _ _ _ _ _ hx,raw_center,raw_center,odd_opposite,
    liftedTest,liftedTest,hg]
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
