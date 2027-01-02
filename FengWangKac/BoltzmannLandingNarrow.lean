import FengWangKac.BoltzmannLandingProfiles

/-! # The residual angular gain when the critical exponent is below three -/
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

theorem narrow (ha : 0 < 3-κ-2*α) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ Z : ℝ in atTop, 17*81*Z*(C/(Z^(1-α))^2) ≤ δ*(1/(16*Z))^(κ-2)/64 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop ha).eventually
      (eventually_ge_atTop (17*81*64*C*16^(κ-2)/δ))] with Z hz hh
  have h₁ := (div_le_iff₀ hδ).mp hh
  have hz₁ : Z*(Z^(κ-2)*Z^(3-κ-2*α)) = (Z^(1-α))^2 := by
    rw [← Real.rpow_add hz,← Real.rpow_mul_natCast hz.le,mul_comm Z,
      ← Real.rpow_add_one hz.ne']
    push_cast
    ring_nf
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hz.le,← hz₁]
  field_simp
  <;> linarith only [h₁]

theorem reciprocal (ha : 0 < a) (ht : θ ∈ Ioc (0:ℝ) (1/(16*a))) :
    a ≤ 1/(16*θ) ∧ θ = 1/(16*(1/(16*θ))) := by
  have hh := ht.1
  exact ⟨(le_div_iff₀ (by positivity)).mpr
    (by linarith only [(le_div_iff₀ (by positivity : 0 < 16*a)).mp ht.2]),by field_simp⟩

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
