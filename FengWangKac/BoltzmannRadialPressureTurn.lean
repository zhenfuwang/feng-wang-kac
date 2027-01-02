import FengWangKac.BoltzmannRadialPressureNormal

/-! # Small tilts of a strip and the displacement of all points under the same orthogonal map -/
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
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

structure Tilt (O : Orthogonal) (d' ζ : Direction) (t : ℝ) : Prop where
  axis : ‖(d':Velocity) + t • (ζ:Velocity)‖ • O d' = (d':Velocity) + t • (ζ:Velocity)
  shift : ∀ v : Velocity, ‖O v - v‖ ≤ 8*t*‖v‖

theorem tilt_exists (d' ζ : Direction) (ht : 0 ≤ t) :
    ∃ O : Orthogonal, Tilt O d' ζ t := by
  let z := (d':Velocity) + t • (ζ:Velocity)
  let d₁ := incoming (z,0)
  have he : ‖z‖ • (d₁:Velocity) = z := by
    have h := FengWangKac.Boltzmann.relative_eq (z,0)
    simpa [Boltzmann.speed,relative,d₁] using h
  have hd := scaled_axis_gap d' d₁ zero_le_one (norm_nonneg z)
  rw [one_mul,one_smul,he,show (d':Velocity)-z = -(t • (ζ:Velocity)) by unfold z; abel,
    norm_neg,norm_smul,Real.norm_of_nonneg ht,unit_norm,mul_one] at hd
  obtain ⟨O,hO,h₁⟩ := near_turn d' d₁
  refine ⟨O,⟨by rw [hO]; exact he,fun v => ?_⟩⟩
  let u₁ := incoming (v,0)
  have hv : ‖v‖ • (u₁:Velocity) = v := by
    simpa [Boltzmann.speed,relative,u₁] using FengWangKac.Boltzmann.relative_eq (v,0)
  have h₂ : O v - v = ‖v‖ • (O u₁ - (u₁:Velocity)) := by
    rw [smul_sub,← map_smul,hv]
  rw [h₂,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd,h₁ u₁]) (norm_nonneg _)

theorem Tilt.strip (ho : Tilt O d' ζ t) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hp : |⟪v,(d':Velocity)⟫_ℝ| ≤ 2*r*θ) :
    |⟪O v,(d':Velocity)⟫_ℝ + t*⟪O v,(ζ:Velocity)⟫_ℝ| ≤ 4*r*θ := by
  have hn := norm_add_le (d':Velocity) (t • (ζ:Velocity))
  rw [norm_smul,unit_norm,unit_norm,Real.norm_of_nonneg ht,mul_one] at hn
  rw [← real_inner_smul_right,← inner_add_right,← ho.axis,real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (show ‖(d':Velocity)+t • (ζ:Velocity)‖ ≤ 2
    by linarith) (abs_nonneg _)).trans (by linarith only [hp])

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
