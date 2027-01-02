import FengWangKac.BoltzmannAngularPressureCriterion
import FengWangKac.BoltzmannRadialPressurePair

/-! # Fitting a spherical cap into the incident hemisphere at every impact angle -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
open Boltzmann (speed)

theorem inside (he : 0 ≤ dot e σ) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ ζ : Direction, ∀ σ' ∈ HSL.cap (ζ:Velocity) (t/4),
      0 ≤ dot e σ' ∧ ‖(σ':Velocity)-σ‖ ≤ 3*t := by
  let z := (σ:Velocity) + t • (e:Velocity)
  let ζ := incoming (z,0)
  have hz : ‖z‖ • (ζ:Velocity) = z := by
    simpa [Boltzmann.speed,relative,ζ] using FengWangKac.Boltzmann.relative_eq (z,0)
  have h₁ := scaled_axis_gap σ ζ zero_le_one (norm_nonneg z)
  rw [one_mul,one_smul,hz,show (σ:Velocity)-z = -(t • (e:Velocity)) by unfold z; abel,
    norm_neg,norm_smul,Real.norm_of_nonneg ht.le,unit_norm,mul_one] at h₁
  have h₂ : t/2 ≤ dot e ζ := by
    have hp : ‖z‖ * dot e ζ = dot e σ + t := by
      rw [dot,dot,← real_inner_smul_right,hz]
      simp [z,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hn := norm_add_le (σ:Velocity) (t • (e:Velocity))
    rw [norm_smul,unit_norm,unit_norm,Real.norm_of_nonneg ht.le,mul_one] at hn
    have hv : ‖z‖ ≤ 2 := by unfold z; linarith
    have h₃ : 0 ≤ dot e ζ := nonneg_of_mul_nonneg_right (by linarith only [hp,ht,he] :
      0 ≤ ‖z‖ * dot e ζ) (by
        by_contra! h
        rw [le_antisymm h (norm_nonneg _),zero_mul] at hp
        linarith)
    linarith only [he,hp,mul_le_mul_of_nonneg_right hv h₃]
  refine ⟨ζ,fun σ' hs => ?_⟩
  change ‖(σ':Velocity)-ζ‖ ≤ t/4 at hs
  have hi := abs_real_inner_le_norm (e:Velocity) ((σ':Velocity)-ζ)
  rw [inner_sub_right,unit_norm,one_mul] at hi
  constructor
  · unfold dot at *
    linarith only [hs,(abs_le.mp hi).1,h₂,ht]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ζ:Velocity) _).trans (by
    rw [norm_sub_rev (ζ:Velocity)]; linarith only [hs,h₁,ht])

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
