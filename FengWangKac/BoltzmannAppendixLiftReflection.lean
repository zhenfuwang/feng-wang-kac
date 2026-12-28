import FengWangKac.BoltzmannAppendixLiftCenter

/-! # Equivalence of transverse reflection and opposite displacement -/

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

namespace Reflection
variable {τ : Spin → Spin}

theorem twist_eq (h : Reflection γ τ) (x : Spin) (ξ : Velocity) :
    twist (τ x).2 ξ = -twist x.2 ξ := by
  rw [twist,twist,h.first,h.second,inner_neg_right,smul_neg,neg_smul,neg_sub_neg]
  abel

theorem curvature_eq (h : Reflection γ τ) (x : Spin) (ξ η : Velocity) :
    curvature (τ x).2 ξ η = -curvature x.2 ξ η := by
  have ht : transverse (τ x).2 η = transverse x.2 η := by rw [transverse,transverse,h.first]
  rw [curvature,curvature,h.second,ht,inner_neg_right,smul_neg,neg_smul]
  abel

theorem recoil_eq (h : Reflection γ τ) (x : Spin) (θ : ℝ) :
    recoil θ (τ x) = recoil (-θ) x := by
  rw [recoil,recoil,h.tangent,smul_neg,neg_div,tan_neg,neg_smul]

theorem rotation_eq (h : Reflection γ τ) (x : Spin) (θ : ℝ) (ξ : Velocity) :
    rotation (τ x) θ ξ = rotation x (-θ) ξ := by
  rw [rotation,rotation,h.twist_eq,smul_neg,neg_div,tan_neg,neg_smul]

theorem drift_eq (h : Reflection γ τ) (x : Spin) (θ : ℝ) (ξ η : Velocity) :
    liftDrift (τ x) θ ξ η = liftDrift x (-θ) ξ η := by
  rw [liftDrift,liftDrift,h.radius,h.curvature_eq,smul_neg,smul_neg,neg_div,tan_neg,neg_smul]

theorem lifted_eq (h : Reflection γ τ) (f : Velocity → ℝ) (K : ℝ)
    (v ξ η : Velocity) (x : Spin) (θ : ℝ) :
    liftedTest f γ K v ξ η (τ x) θ = liftedTest f γ K v ξ η x (-θ) := by
  have hg : gainFactor γ (-θ) = gainFactor γ θ := by rw [gainFactor,gainFactor,neg_div,cos_neg]
  simp only [liftedTest,hg,centeredLift,liftPrincipal,radialOne,radialTwo,
    h.radius,h.first,h.partner_eq,h.drift_eq,liftedRemainder,scoreRemainder,lift,h.rotation_eq,
    centeredShift,scoreChange,shiftedScore,shiftRatio,raised,h.recoil_eq]

theorem balanced_eq (h : Reflection γ τ) (hw : Weight f c C s A) (K : ℝ)
    (v ξ η : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    balancedTest f γ K v ξ η θ (τ z₀) = balancedTest f γ K v ξ η θ z₀ := by
  rw [lifted_mean hw _ _ _ _ _ _ (show 0 < (τ z₀).1 by rwa [h.radius]),
    lifted_mean hw _ _ _ _ _ _ hx,h.lifted_eq,h.lifted_eq,h.partner_eq,neg_neg,add_comm]

end Reflection

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
