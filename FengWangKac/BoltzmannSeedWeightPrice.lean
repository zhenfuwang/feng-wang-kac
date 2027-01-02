import FengWangKac.BoltzmannSeedFloorLimit
import FengWangKac.BoltzmannSeedFloorWeights
import FengWangKac.BoltzmannUniformScoreLimit

/-! # Uniform costs for weighted Fisher estimates with varying angular kernels -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

open Fisher.Weighted (radialPrice radialPrice_pos)

def upper (j : ℕ) (B γ₀ : ℝ) :=
  81/2*((2*PowerWeight.factor j)*(B/4+B)*radialPrice γ₀)

theorem upper_pos (j : ℕ) (hB : 0 < B) (γ₀ : ℝ) : 0 < upper j B γ₀ := by
  have := PowerWeight.factor_pos j
  have := radialPrice_pos γ₀
  unfold upper
  positivity

theorem price_le (j : ℕ) (hb : Bounds b B l ν₀) (h₀ : VerySoft γ₀)
    (hγ : VerySoft γ) (he : γ₀ ≤ γ) : PowerWeight.price j b γ ≤ upper j B γ₀ := by
  obtain ⟨_,_,_,_,hp,hν⟩ := hb.power
  refine (UniformCrossing.price_le b j h₀ hγ he).trans ?_
  unfold PowerWeight.price upper
  rw [WeightedLimit.first_eq hp hν]
  have := PowerWeight.factor_pos j
  have := radialPrice_pos γ₀
  have := hb.first
  have := hb.second
  gcongr

theorem moments (h₀ : VerySoft γ₀) (k : ℕ) (I N : ℝ) :
    ∃ M > (0:ℝ), ∀ ⦃b : Angular⦄ ⦃β : ℝ → ℝ⦄
      ⦃ν₀ l D γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      PowerAngles b β ν₀ (π/2) l D → γ ∈ Icc γ₀ (-2) →
      SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → information (u 0) ≤ I →
      moment (2*(k+6)) (u 0) ≤ N →
      ∀ t ∈ Icc 0 T, ∀ i ≤ k, moment i (u t) ≤ M := by
  obtain ⟨K,hK,h⟩ := Uniform.fisher_increment h₀ k I N
  refine ⟨|N|+K,by positivity,?_⟩
  intro b β ν₀ l D γ Λ T c C a A L u hb hγ hg hd hu hi hn t ht i he
  have hE := (Uniform.moment_le hu.initial (by omega : 0 < 2*(k+6)) (by omega : 2 ≤ 2*(k+6))).trans hn
  exact (Uniform.moment_le (hu.slice t ht) (by omega : 0 < 2*(k+6)) (by omega)).trans
    ((h hb hγ hg hd hu hi hE t ht).trans (add_le_add_right (hn.trans (le_abs_self N)) K))

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
