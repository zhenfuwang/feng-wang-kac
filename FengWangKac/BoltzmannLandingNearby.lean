import FengWangKac.BoltzmannLandingProfiles

/-! # Transporting the high pressure condition and the mass envelope to nearby centers -/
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
local notation "spd" => Boltzmann.speed

theorem guard_move (hf : Density f) (hR : 0 < R) (hx : ‖y-x‖ ≤ 2*R) :
    guard f y R ≤ 81*guard f x R := by
  refine csSup_le (values_nonempty _ _ _) ?_
  rintro _ ⟨ρ,hρ,rfl⟩
  have hp := hR.trans_le hρ
  have h₁ := enlarged (x:=y) (r:=ρ) hf hR (le_refl (guard f x R))
    (show 1 ≤ 3*ρ/R by rw [le_div_iff₀ hR];linarith)
    (by rw [div_mul_cancel₀ _ hR.ne'];linarith)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (R/ρ)^4)).trans_eq ?_
  field_simp
  <;> ring

theorem high_move (hf : Density f) (hR : 0 < R) (hk : 0 < κ)
    (hx : ‖y-x‖ ≤ 2*R) (hp : 3^κ*H ≤ pressure f R κ x) :
    H ≤ pressure f R κ y := by
  have h₁ := CriticalBand.shift hf hk hR hR le_rfl (by simp : R ≤ 1*R) y x
  have h₂ : 1+‖y-x‖/R ≤ 3 := by linarith [(div_le_iff₀ hR).mpr hx]
  exact le_of_mul_le_mul_left (hp.trans (h₁.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) h₂ hk.le) (pressure_nn hf _ _ _)))) (by positivity)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
