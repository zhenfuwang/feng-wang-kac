import FengWangKac.BoltzmannAppendixRadialFactors

/-! # Splitting the contact integrands into principal and lower-order terms -/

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

def defect (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) :=
  ratio f v x θ - f (partner v x)

def gainOne (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) (ξ : Velocity) :=
  slopeGain f θ x.2 (post v x θ) (other v x θ) ξ

def gainTwo (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) (ξ η : Velocity) :=
  bendGain f θ x.2 (post v x θ) (other v x θ) ξ η

def transportError (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) (ξ η : Velocity) :=
  (slope f (post v x θ) - slope f (other v x θ)) (acceleration x θ ξ η)

def firstError (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) (x : Spin) :=
  2 * slope f v ξ * radialOne γ x ξ * defect f v x θ / K

def mixedError (f : Velocity → ℝ) (γ : ℝ) (v ξ η : Velocity) (θ : ℝ) (x : Spin) :=
  radialOne γ x ξ * (ratio f v x θ * gainOne f v x θ η - f (partner v x) * slope f v η)

def secondError (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (θ : ℝ) (x : Spin) :=
  (ratio f v x θ * transportError f v x θ ξ η +
    mixedError f γ v ξ η θ x + mixedError f γ v η ξ θ x +
    radialTwo γ x ξ η * defect f v x θ) / K

def firstForm (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) (x : Spin) :=
  ratio f v x θ * firstBracket f K θ x.2 v (post v x θ) (other v x θ) ξ -
    f (partner v x) + firstError f γ K v ξ θ x

def secondForm (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (θ : ℝ) (x : Spin) :=
  ratio f v x θ * secondBracket f K θ x.2 v (post v x θ) (other v x θ) ξ η -
    f (partner v x) + secondError f γ K v ξ η θ x

theorem mixed_split (f : Velocity → ℝ) (γ : ℝ) (v ξ η : Velocity) (θ : ℝ) (x : Spin) :
    mixedError f γ v ξ η θ x = radialOne γ x ξ *
      (ratio f v x θ * (gainOne f v x θ η - slope f v η) + defect f v x θ * slope f v η) := by
  rw [mixedError,defect]
  ring

theorem gainOne_sub (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) (ξ : Velocity) :
    gainOne f v x θ ξ - slope f v ξ =
      (slope f (post v x θ) - slope f v) ξ +
        (slope f (other v x θ) - slope f (post v x θ)) (rightJet θ x.2 ξ) := by
  rw [gainOne,slopeGain,pairSlope,left_split,map_sub,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sub_apply]
  ring

theorem firstForm_eq (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) (x : Spin) :
    firstForm f γ K v ξ θ x = defect f v x θ + 2*slope f v ξ *
      (ratio f v x θ * (gainOne f v x θ ξ - slope f v ξ) +
        radialOne γ x ξ * defect f v x θ) / K := by
  unfold firstForm firstBracket gainOne firstError defect
  ring

theorem secondForm_eq (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (θ : ℝ) (x : Spin) :
    secondForm f γ K v ξ η θ x = defect f v x θ +
      (ratio f v x θ * (gainTwo f v x θ ξ η - bend f v ξ η + transportError f v x θ ξ η) +
        mixedError f γ v ξ η θ x + mixedError f γ v η ξ θ x +
        radialTwo γ x ξ η * defect f v x θ) / K := by
  unfold secondForm secondBracket gainTwo secondError defect
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
