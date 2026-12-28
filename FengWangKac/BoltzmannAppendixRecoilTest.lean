import FengWangKac.BoltzmannAppendixRecoilJets

/-! # The pointwise balanced Hessian test in terms of the shifted score -/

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

def liftPrincipal (f : Velocity → ℝ) (K : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :=
  shiftRatio f v x θ - 1 + shiftRatio f v x θ *
    (bend f (raised v x θ) (lift x θ ξ) (lift x θ η) - bend f v ξ η) / K

def liftBase (f : Velocity → ℝ) (K : ℝ) (v ξ η w : Velocity) :=
  1 + (slope f v ξ * slope f w η + slope f w ξ * slope f v η + bend f w ξ η) / K

def rawLift (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (x : Spin) (θ : ℝ) :=
  liftPrincipal f K v ξ η x θ + (shiftedScore f v x θ (liftDrift x θ ξ η) +
    radialOne γ x ξ * (shiftedScore f v x θ (lift x θ η) - slope f v η) +
    radialOne γ x η * (shiftedScore f v x θ (lift x θ ξ) - slope f v ξ) +
    radialTwo γ x ξ η * (shiftRatio f v x θ - 1)) / K

theorem moving_displaced (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (γ K : ℝ) (v ξ η : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    movingTest (displaced f θ) f γ K v ξ η z₀ = f (partner v z₀) * rawLift f γ K v ξ η z₀ θ := by
  rw [movingTest,twice_moving (displaced_smooth hf θ) _ _ _ _ hx,
    single_first hf hp _ _ _ hx,single_first hf hp _ _ _ hx,single_second hf hp _ _ _ _ hx,
    displaced_at hp,testWeight,rawLift,liftPrincipal]
  field_simp [(hp v).ne']
  ring

theorem fixed_baseline (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (K : ℝ) (v ξ η : Velocity) (x : Spin) :
    fixedTest f K v ξ η x = f (partner v x) * liftBase f K v ξ η (partner v x) := by
  have hb : ContDiff ℝ 2 (baseline f) := rayProduct_smooth hf _ _
  have ho (z : Velocity) : observation (translate z) = z := rfl
  have hi (z : Velocity) : incoming (translate z) = z := sub_zero _
  rw [fixedTest,fixed,fixed_derivative hb,baseline,relative_second hf hp,rayProduct,
    observation_at,incoming_at,ho,ho,hi,hi,pairBend,testWeight,liftBase]
  field_simp [(hp v).ne']
  ring

theorem balanced_formula (hw : Weight f c C s A)
    (γ K : ℝ) (v ξ η : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    balancedTest f γ K v ξ η θ z₀ = f (partner v z₀) *
      (gainFactor γ θ / 2 * (rawLift f γ K v ξ η z₀ θ + rawLift f γ K v ξ η z₀ (-θ)) +
        (gainFactor γ θ - 1) * liftBase f K v ξ η (partner v z₀)) := by
  rw [balancedTest,balanced,movingTest_add (displaced_smooth hw.smooth _)
    (displaced_smooth hw.smooth _) _ _ _ _ _ _ hx,moving_displaced hw.smooth hw.pos _ _ _ _ _ _ hx,
    moving_displaced hw.smooth hw.pos _ _ _ _ _ _ hx,fixed_baseline hw.smooth hw.pos]
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
