import FengWangKac.BoltzmannLandingTuning

/-! # Almost quadratic mass decay at all sufficiently high pressures -/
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

theorem profiles (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (hu : κ ≤ 3) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hs : 0 ≤ s) (hs' : s < s₀) (hK : 1 ≤ K)
    (hα : 0 < α) (ha : α ≤ 1/2) :
    ∃ C > (0:ℝ), ∀ᶠ Z : ℝ in atTop, ∃ H ≥ (1:ℝ), Profile u s₀ T κ Z (C/(Z^(1-α))^2) H := by
  have hk' : 0 < κ := by linarith
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν
  obtain ⟨τ,B,hτ,hB,hw⟩ := CriticalBand.window hl hb hg hν hk hu he hs hK hm
  have hi := coefficient_nn hg.size hK hν he
  have hi' := zero_lt_one.trans_le (spread_one hB hk')
  obtain ⟨d,hd,hd'⟩ := CriticalBand.duration
    (show 0 ≤ 32*(coefficient γ G ν₀ κ K * spread B κ) by positivity)
  have hδ := lt_min hτ hd
  have hc : coefficient γ G ν₀ κ K * spread B κ * min τ d ≤ 1/64 := by
    linarith only [hd',mul_le_mul_of_nonneg_left (min_le_right τ d) (mul_nonneg hi hi'.le)]
  obtain ⟨X,hX⟩ := margin hb.lower_pos D G ν₀ κ (spread B κ)
  obtain ⟨n,U,_,hf⟩ := fits hb.lower_pos hα ha G ν₀
  refine ⟨_,budget_pos hb.lower_pos hb.upper_pos hX,?_⟩
  have hp := damp_pos hb.lower_pos ν₀
  filter_upwards [eventually_gt_atTop (0:ℝ),hf,delayed hα hb.exponent.1
    (show 0 < damp l ν₀/4 * min τ d by positivity)] with Z hz hfit hv
  have h := hfit.profile hl hb hg hk' he hν hm hs hs' hw hB hδ (min_le_left _ _) hc hX hv
  rw [← Real.rpow_add hz,show α+(1-α) = 1 by ring,Real.rpow_one] at h
  exact h

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
