import FengWangKac.BoltzmannLandingProfile

/-! # Polynomial suppression outside the pressure window -/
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

theorem remote_decay (hz : 16 ≤ Z) (hU : 0 < U) (h : 4*U ≤ Z^(α/2))
    (hα : 0 < α) (hn : 3/α ≤ (n:ℝ)) :
    16*(4*(U*Z^(1-α))/(Z^α*Z^(1-α)))^(2*n) ≤ 1/(Z^(1-α))^2 := by
  have hz' : 0 < Z := by linarith
  have he : 4*(U*Z^(1-α))/(Z^α*Z^(1-α)) ≤ Z^(-(α/2)) := by
    rw [← mul_assoc,mul_div_mul_right _ _ (by positivity),Real.rpow_neg hz'.le,
      ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show Z^α = Z^(α/2)*Z^(α/2) by rw [← Real.rpow_add hz'];ring_nf]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine (mul_le_mul hz (pow_le_pow_left₀ (by positivity) he (2*n)) (by positivity)
    hz'.le).trans ?_
  rw [← Real.rpow_mul_natCast hz'.le,← Real.rpow_mul_natCast hz'.le,
    one_div,← Real.rpow_neg hz'.le,← Real.rpow_one Z,Real.rpow_one]
  conv_lhs => lhs; rw [← Real.rpow_one Z]
  rw [← Real.rpow_add hz']
  apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Z)
  push_cast
  linarith [(div_le_iff₀ hα).mp hn]

theorem delayed (hα : 0 < α) (hν : 0 < ν₀) (hh : 0 < c) :
    ∀ᶠ Z : ℝ in atTop, exp (-(c*(Z^α)^ν₀)) ≤ 1/(Z^(1-α))^2 := by
  have h := mul_pos hα hν
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (((1-α)*2)/(α*ν₀)) c hh).comp (tendsto_rpow_atTop h)
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (ge_mem_nhds
    (show (0:ℝ) < 1 by norm_num))] with Z hz ht
  change (Z^(α*ν₀))^(((1-α)*2)/(α*ν₀)) * exp (-c*Z^(α*ν₀)) ≤ 1 at ht
  rw [← Real.rpow_mul hz.le,mul_div_cancel₀ _ h.ne',neg_mul] at ht
  rw [← Real.rpow_mul hz.le,le_div_iff₀' (by positivity),← Real.rpow_mul_natCast hz.le]
  push_cast
  exact ht

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
