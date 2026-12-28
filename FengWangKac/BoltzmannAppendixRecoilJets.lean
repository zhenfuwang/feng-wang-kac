import FengWangKac.BoltzmannAppendixBalancedAverage

/-! # First and second variations of the lifted recoil velocity -/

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

def rotation (x : Spin) (θ : ℝ) (ξ : Velocity) := tan (θ/2) • twist x.2 ξ

def lift (x : Spin) (θ : ℝ) (ξ : Velocity) := ξ + rotation x θ ξ

def liftDrift (x : Spin) (θ : ℝ) (ξ η : Velocity) :=
  tan (θ/2) • (x.1⁻¹ • curvature x.2 ξ η)

def shiftedScore (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ) : Covector :=
  shiftRatio f v x θ • slope f (raised v x θ)

theorem shiftedScore_apply (f : Velocity → ℝ) (v : Velocity) (x : Spin) (θ : ℝ)
    (z : Velocity) : shiftedScore f v x θ z = shiftRatio f v x θ * slope f (raised v x θ) z := rfl

theorem shifted_variation (x : Spin) (θ : ℝ) (ξ η : Velocity) :
    shifted θ (variationVector x ξ η) = liftDrift x θ ξ η := by
  rw [shifted,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    observation_eq,lateral_eq,variationVector,zero_add]
  rfl

theorem single_first (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    steered (displaced f θ) ξ (node v z₀) = f v * f (partner v z₀) *
      (shiftedScore f v z₀ θ (lift z₀ θ ξ) - slope f v ξ) := by
  rw [displaced_first hf hp _ _ _ hx,shiftedScore_apply,lift,map_add,rotation,shiftTurn]

theorem single_second (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (v ξ η : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    twiceSteered (displaced f θ) v ξ η z₀ = f v * f (partner v z₀) *
      (shiftRatio f v z₀ θ * bend f (raised v z₀ θ) (lift z₀ θ ξ) (lift z₀ θ η) -
       bend f v ξ η + shiftedScore f v z₀ θ (liftDrift z₀ θ ξ η)) := by
  have hb : ContDiff ℝ 2 (baseline f) := rayProduct_smooth hf _ _
  rw [displaced,twiceSteered_sub (rayProduct_smooth hf _ _) hb,baseline_second hf hp,
    twiceSteered,relative_second hf hp,relative_first (hf.differentiable (by norm_num)) hp,
    shifted_product hp,shifted_at,incoming_at]
  change _ + _ * pairSlope _ _ _ (shifted θ (variationVector z₀ ξ η))
    (incoming (variationVector z₀ ξ η)) - _ = _
  have hi : incoming (variationVector z₀ ξ η) = 0 := sub_zero _
  simp only [shifted_motion _ _ _ hx,incoming_motion,shifted_variation,hi,
    pairSlope,pairBend,map_zero,mul_zero,zero_mul,add_zero,
    shiftedScore_apply,raised,lift,rotation]
  ring

theorem twiceSteered_add (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ)
    (v ξ η : Velocity) (x : Spin) :
    twiceSteered (Φ+Ψ) v ξ η x = twiceSteered Φ v ξ η x + twiceSteered Ψ v ξ η x := by
  unfold twiceSteered
  rw [field_add_second hΦ hΨ,field_add (hΦ.differentiable (by norm_num)) (hΨ.differentiable (by norm_num))]
  simp only [Pi.add_apply,ContinuousLinearMap.add_apply]
  ring

theorem movingTest_add (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ)
    (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (hx : 0 < z₀.1) :
    movingTest (Φ+Ψ) f γ K v ξ η z₀ =
      movingTest Φ f γ K v ξ η z₀ + movingTest Ψ f γ K v ξ η z₀ := by
  have he (d : Velocity) : steered (Φ+Ψ) d (node v z₀) =
      steered Φ d (node v z₀) + steered Ψ d (node v z₀) := by
    rw [steered,field_add (hΦ.differentiable (by norm_num)) (hΨ.differentiable (by norm_num))]
    rfl
  unfold movingTest
  rw [twice_moving (Φ := Φ+Ψ) (hΦ.add hΨ) _ _ _ _ hx,twice_moving hΦ _ _ _ _ hx,
    twice_moving hΨ _ _ _ _ hx,he,he,twiceSteered_add hΦ hΨ,Pi.add_apply]
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
