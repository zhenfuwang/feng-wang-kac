import FengWangKac.BoltzmannAngularPressureCriterion
import FengWangKac.BoltzmannNearTurn

/-! # A transverse unit normal to the cone axis and observation point -/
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

open Submodule Module

theorem normal (x : Velocity) (e : Direction) :
    ∃ d : Direction, ⟪x,(d:Velocity)⟫_ℝ = 0 ∧ ⟪(e:Velocity),(d:Velocity)⟫_ℝ = 0 := by
  classical
  let X : Set Velocity := {x,(e:Velocity)}
  have hx : X.toFinset.card < finrank ℝ Velocity := by
    rw [show finrank ℝ Velocity = 3 by simp [Velocity]]
    simp only [X,toFinset_insert,toFinset_singleton]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp)
  have hn : (span ℝ X)ᗮ ≠ ⊥ := mt orthogonal_eq_bot_iff.mp
    (span_lt_top_of_card_lt_finrank hx).ne
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hh : (incoming (v,0) : Velocity) ∈ (span ℝ X)ᗮ := by
    rw [incoming_eq (by change ‖v-(0:Velocity)‖ ≠ 0; simp [hv'])]
    exact Submodule.smul_mem _ _ (by simpa [relative] using hv)
  exact ⟨incoming (v,0),hh x (subset_span (by simp [X])),
    hh e (subset_span (by simp [X]))⟩

theorem thin (hd : ⟪x-o,(d':Velocity)⟫_ℝ = 0)
    (he : ⟪(e:Velocity),(d':Velocity)⟫_ℝ = 0)
    (hw : w ∈ AngularPressure.cone x e θ) (hθ : 0 ≤ θ) (hr : ‖x-w‖ ≤ 2*r) :
    |⟪w-o,(d':Velocity)⟫_ℝ| ≤ 2*r*θ := by
  have hp := abs_real_inner_le_norm (Transverse.side e (x-w)) (d':Velocity)
  rw [Transverse.sine_scale,unit_norm,mul_one] at hp
  have hx : ⟪Transverse.side e (x-w),(d':Velocity)⟫_ℝ = -⟪w-o,(d':Velocity)⟫_ℝ := by
    rw [Transverse.side,inner_sub_left,real_inner_smul_left,he,mul_zero,sub_zero,
      show x-w = (x-o)-(w-o) by abel,inner_sub_left,hd,zero_sub]
  rw [hx,abs_neg] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hr hθ))

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
