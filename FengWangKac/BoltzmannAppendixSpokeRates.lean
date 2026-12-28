import FengWangKac.BoltzmannAppendixSpokeMotion

/-! # Differentiating the spoke ratios along the horizontal lift -/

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

theorem normal_motion (v ξ η : Velocity) (hx : 0 < z₀.1) :
    Along (node v z₀) (steerVector η (node v z₀)) (normalRatio ξ)
      ((⟪ξ,η⟫_ℝ - 2*⟪ξ,ray z₀.2⟫_ℝ*⟪η,ray z₀.2⟫_ℝ) / z₀.1^2) := by
  have hn := node_ne v hx
  have he := along_first (node v z₀) (steerVector η (node v z₀))
  refine ((he.inner_left ξ).div he.norm_sq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).replace ?_
  simp only [steerVector,node,real_inner_smul_right,
    norm_smul,Real.norm_of_nonneg hx.le,ray_norm,mul_one]
  field_simp

theorem side_motion (v ξ η : Velocity) (hx : 0 < z₀.1) :
    Along (node v z₀) (steerVector η (node v z₀)) (sideRatio ξ)
      ((⟪ξ,twist z₀.2 η⟫_ℝ - 2*⟪ξ,side z₀.2⟫_ℝ*⟪η,ray z₀.2⟫_ℝ) / z₀.1^2) := by
  have hn := node_ne v hx
  have he := along_first (node v z₀) (steerVector η (node v z₀))
  refine (((along_second _ _).inner_left ξ).div he.norm_sq
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).replace ?_
  simp only [steerVector,steer_node v η hx]
  simp only [node,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hx.le,ray_norm,mul_one]
  field_simp

theorem steer_motion (v ξ η : Velocity) (hx : 0 < z₀.1) :
    Along (node v z₀) (steerVector η (node v z₀)) (steer ξ)
      (z₀.1⁻¹ • curvature z₀.2 ξ η) := by
  refine (((normal_motion v ξ η hx).smul (along_second _ _)).sub
    ((side_motion v ξ η hx).smul (along_first _ _))).replace ?_
  rw [normalRatio_node v ξ hx,sideRatio_node v ξ hx]
  simp only [steerVector,steer_node v η hx]
  simp only [node,curvature,twist,transverse,inner_sub_right,
    real_inner_smul_right]
  have he (a : ℝ) : a/z₀.1^2*z₀.1 = a/z₀.1 := by field_simp
  simp only [smul_smul,he]
  module

theorem radial_motion (γ : ℝ) (v ξ η : Velocity) (hx : 0 < z₀.1) :
    Along (node v z₀) (steerVector η (node v z₀)) (fun y => γ * normalRatio ξ y)
      (radialTwo γ z₀ ξ η - radialOne γ z₀ ξ * radialOne γ z₀ η) := by
  refine ((Along.const _ _ γ).mul (normal_motion v ξ η hx)).replace ?_
  unfold radialTwo radialOne
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
