import FengWangKac.BoltzmannLandingDensity

/-! # Angular aperture of a collision target and an interior cap in the larger target -/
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

theorem jump (p : Pair) (σ σ₀ : Direction) :
    ‖(outgoing p σ).1-(outgoing p σ₀).1‖ =
      Boltzmann.speed p / 2 * ‖(σ:Velocity)-σ₀‖ := by
  simp only [outgoing,assemble,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg (speed_nonneg p)]
  norm_num
  ring

theorem aperture (hd : 0 < Boltzmann.speed p)
    (h : ‖(outgoing p σ).1-x‖ ≤ r) (h₀ : ‖(outgoing p σ₀).1-x‖ ≤ r) :
    ‖(σ:Velocity)-σ₀‖ ≤ 4*r/Boltzmann.speed p := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (outgoing p σ).1 x (outgoing p σ₀).1
  rw [jump,norm_sub_rev x] at ht
  rw [le_div_iff₀ hd]
  linarith only [ht,h,h₀]

theorem larger (hr : 0 < r) (ha : 128*r ≤ a) (hu : 4*a ≤ R)
    (hx : ‖x-y‖ ≤ R/4) (hd : 0 < Boltzmann.speed p)
    (h₀ : ‖(outgoing p σ₀).1-x‖ ≤ r) (h : ‖(σ:Velocity)-σ₀‖ ≤ (a/Boltzmann.speed p)/8) :
    1/2 ≤ gain (CapMass.cap R) y p σ := by
  have hR : 0 < R := by linarith
  have hi : ‖(outgoing p σ).1-(outgoing p σ₀).1‖ ≤ a/16 := by
    rw [jump]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Boltzmann.speed p/2)).trans_eq ?_
    field_simp
    ring
  have hj : ‖(outgoing p σ).1-y‖ ≤ R/2 := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (outgoing p σ).1 (outgoing p σ₀).1 y
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (outgoing p σ₀).1 x y
    linarith only [hi,h₀,hx,hr,ha,hu,h₁,h₂]
  rw [gain,CapMass.cap_inside hR (by linarith)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hj 2
  have hv : ‖(outgoing p σ).1-y‖^2 / R^2 ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh]
  linarith only [hv]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
