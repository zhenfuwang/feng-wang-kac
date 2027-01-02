import FengWangKac.BoltzmannLandingWait

/-! # A time interval adapted to the pressure at its right endpoint -/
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

def boost (κ : ℝ) : ℝ := 4*2^κ

theorem boost_pos (κ : ℝ) : 0 < boost κ := by unfold boost; positivity

def spread (B κ : ℝ) := boost κ * B^2

theorem spread_one (hB : 1 ≤ B) (hk : 0 < κ) : 1 ≤ spread B κ := by
  have hi := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hk.le
  exact one_le_mul_of_one_le_of_one_le (by unfold boost; linarith) (one_le_pow₀ hB)

structure Threshold (γ G ν₀ κ K J A P : ℝ) : Prop extends High γ G ν₀ κ K J A P where
  one : 1 ≤ P
  room : K*(J^4)^κ ≤ P

theorem threshold (hJ : 0 < J) (γ G ν₀ κ K A : ℝ) :
    ∃ H ≥ (1:ℝ), ∀ P ≥ H, Threshold γ G ν₀ κ K J A P := by
  let H := max (max 1 (K*(J^4)^κ))
    (max (fixed γ G ν₀ κ K A) (nearPrice γ G ν₀ κ K J * J^2))
  have h₁ : 1 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨H,h₁,fun P hP => ?_⟩
  have ⟨ha,hb⟩ := max_le_iff.mp (max_le_iff.mp hP).1
  have hc := max_le_iff.mp (max_le_iff.mp hP).2
  exact ⟨⟨zero_lt_one.trans_le ha,hc.1,(le_div_iff₀ (by positivity : 0 < J^2)).mpr hc.2⟩,ha,hb⟩

theorem align (h : Window u κ ν₀ τ B s T)
    (hs : s ≤ s₀) (ht : t ∈ Icc s₀ T) (hR : 0 < R)
    (hδ : t-s₀ ≤ τ*R^ν₀) (hk : 0 < κ) (hB : 1 ≤ B)
    (hp : 1+pressure (u t) R κ y = boost κ * B * P)
    (hh : Threshold γ G ν₀ κ K J A P) (hz : z₁ ∈ Icc s₀ t) :
    1+2^κ*(K*(J^4)^κ+P) ≤ 1+pressure (u z₁) R κ y ∧
    1+pressure (u z₁) R κ y ≤ spread B κ*P := by
  have h₁ := h _ _ hs ht.2 _ hR hδ y
  have h₂ := right_mem_Icc.mpr ht.1
  have h₃ := h₁ t h₂ z₁ hz
  have h₄ := h₁ z₁ hz t h₂
  rw [hp] at h₃ h₄
  constructor
  · have hi := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hk.le
    refine le_trans (b := boost κ * P) ?_ (le_of_mul_le_mul_left
      (by linarith only [h₃] : B * (boost κ*P) ≤ B * _) (zero_lt_one.trans_le hB))
    unfold boost
    linarith only [one_le_mul_of_one_le_of_one_le hi hh.one,
      mul_le_mul_of_nonneg_left hh.room (by positivity : 0 ≤ (2:ℝ)^κ)]
  exact h₄.trans_eq (by unfold spread; ring)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
