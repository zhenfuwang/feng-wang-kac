import FengWangKac.BoltzmannAppendixLiftAbsorption

/-! # The cutoff-independent Hessian principle from a prior logarithmic gradient bound -/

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

theorem bend_principle (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (c C s A : ℝ) : BendPrinciple b γ hb.exponent.1 c C s A := by
  intro U hU
  by_cases hs : 0 < s
  · let L := jetScale c C s A * √U
    let N := recoilScale c C s A L
    obtain ⟨ζ,hz,hc⟩ := recoil_angle hs N
    let M := 2 * recoilPrice C s N * grazingPrice b γ ν₀ l D' +
      farBendCost c C s A ζ * allowanceCost b γ
    refine ⟨max 0 M,le_max_left _ _,?_⟩
    intro ε he f hg C' L' hf hu K v ξ η ha
    have hw : Weight f c C s A := ⟨hg,hf.smooth⟩
    have hj : ScoreSize f L := score_size hw hu hU
    exact (lift_reduction hb hγ he hz hf hw ha (recoilPrice_nonneg hw N)
      (lifted_control hw hj ha hγ _ hz hc)).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 M) (sq_nonneg _))
  exact ⟨0,le_rfl,fun _ _ _ hg => (hs hg.decay).elim⟩

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
