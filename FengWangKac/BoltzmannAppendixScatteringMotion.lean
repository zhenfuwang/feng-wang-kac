import FengWangKac.BoltzmannAppendixProjectedMotion

/-! # The gain and loss derivatives along a horizontally transported pair -/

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

theorem steered_sub (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ)
    (ξ : Velocity) (y : RayPoint) :
    steered (Φ-Ψ) ξ y = steered Φ ξ y - steered Ψ ξ y := by
  rw [steered,field_sub (hΦ.differentiable (by norm_num)) (hΨ.differentiable (by norm_num))]
  rfl

theorem twiceSteered_sub (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ)
    (v ξ η : Velocity) (x : Spin) :
    twiceSteered (Φ-Ψ) v ξ η x = twiceSteered Φ v ξ η x - twiceSteered Ψ v ξ η x := by
  unfold twiceSteered
  rw [field_sub_second hΦ hΨ,field_sub (hΦ.differentiable (by norm_num)) (hΨ.differentiable (by norm_num))]
  simp only [Pi.sub_apply,ContinuousLinearMap.sub_apply]
  ring

theorem product_at (hp : ∀ v, 0 < f v) (v : Velocity) (x : Spin) (θ : ℝ) :
    rayProduct f (fired θ) (returned θ) (node v x) = f v * ratio f v x θ := by
  rw [rayProduct,fired_at,returned_at,ratio,gainRatio]
  field_simp [(hp v).ne']

theorem scattering_at (hp : ∀ v, 0 < f v) (v : Velocity) (x : Spin) (θ : ℝ) :
    scattering f θ (node v x) = f v * defect f v x θ := by
  rw [scattering,Pi.sub_apply,product_at hp,baseline,rayProduct,observation_at,incoming_at,
    defect,mul_sub]

theorem scattering_first (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    steered (scattering f θ) ξ (node v z₀) = f v *
      (ratio f v z₀ θ * gainOne f v z₀ θ ξ - f (partner v z₀) * slope f v ξ) := by
  have hd := hf.differentiable (by norm_num)
  have hb : ContDiff ℝ 2 (baseline f) := rayProduct_smooth hf _ _
  rw [scattering,steered_sub (rayProduct_smooth hf _ _) hb,baseline_first hd hp,
    steered,relative_first hd hp,product_at hp,fired_at,returned_at,
    fired_motion _ _ _ hx,returned_motion _ _ _ hx,gainOne,slopeGain]
  ring

theorem scattering_second (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (v ξ η : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    twiceSteered (scattering f θ) v ξ η z₀ = f v *
      (ratio f v z₀ θ * (gainTwo f v z₀ θ ξ η + transportError f v z₀ θ ξ η) -
        f (partner v z₀) * bend f v ξ η) := by
  have hb : ContDiff ℝ 2 (baseline f) := rayProduct_smooth hf _ _
  rw [scattering,twiceSteered_sub (rayProduct_smooth hf _ _) hb,baseline_second hf hp,
    twiceSteered,relative_second hf hp,relative_first (hf.differentiable (by norm_num)) hp,
    product_at hp,fired_at,returned_at]
  change _ + _ * pairSlope _ _ _ (fired θ (variationVector z₀ ξ η))
    (returned θ (variationVector z₀ ξ η)) - _ = _
  simp only [fired_motion _ _ _ hx,returned_motion _ _ _ hx,fired_variation,returned_variation,
    gainTwo,bendGain,transportError,ContinuousLinearMap.sub_apply,pairSlope,map_neg]
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
