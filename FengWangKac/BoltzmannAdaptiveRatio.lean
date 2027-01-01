import FengWangKac.BoltzmannAdaptiveGrowth

/-! # A distance-dependent angular cutoff and its power savings -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

def aperture (L Q : ℝ) := min (L^(1/8:ℝ)) (Q^(1/8:ℝ))
def saving (ν₀ : ℝ) := ν₀/8

theorem aperture_low (hL : 256 ≤ L) : 2 ≤ L^(1/8:ℝ) := by
  have h : ((2:ℝ)^8)^(1/8:ℝ) ≤ L^(1/8:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by norm_num; exact hL) (by norm_num)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  norm_num at h
  exact h

theorem aperture_le (hL : 256 ≤ L) (Q : ℝ) : 16 * aperture L Q ≤ L := by
  have hh := aperture_low hL
  have hl : 0 < L := by linarith
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  have h : 16 ≤ L^(7/8:ℝ) := by
    have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 7
    rw [← Real.rpow_mul_natCast hl.le,show 1/8*(↑(7:ℕ):ℝ) = 7/8 by norm_num] at hx
    linarith
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L^(1/8:ℝ))).trans_eq
    (by rw [← Real.rpow_add hl,show (7/8:ℝ)+1/8 = 1 by norm_num,Real.rpow_one])

theorem aperture_small (hL : 256 ≤ L) (hQ : 256 ≤ Q) (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    (aperture L Q)^5/L ≤ L^(-saving ν₀) ∧
    (aperture L Q)^(-ν₀) ≤ L^(-saving ν₀)+Q^(-saving ν₀) ∧
    aperture L Q / Q ≤ Q^(-saving ν₀) := by
  have hl : 1 ≤ L := by linarith
  have hq : 1 ≤ Q := by linarith
  have hl' := zero_lt_one.trans_le hl
  have hq' := zero_lt_one.trans_le hq
  have ha : 0 ≤ aperture L Q := le_min (by positivity) (by positivity)
  refine ⟨?_,?_,?_⟩
  · refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha (min_le_left _ _) 5) hl'.le).trans ?_
    rw [← Real.rpow_mul_natCast hl'.le,div_le_iff₀ hl',← Real.rpow_add_one hl'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hl (by unfold saving; push_cast; linarith [hν.2])
  · unfold aperture
    rcases min_choice (L^(1/8:ℝ)) (Q^(1/8:ℝ)) with h|h
    · rw [h,← Real.rpow_mul hl'.le,show 1/8 * -ν₀ = -saving ν₀ by unfold saving; ring]
      exact le_add_of_nonneg_right (by positivity)
    rw [h,← Real.rpow_mul hq'.le,show 1/8 * -ν₀ = -saving ν₀ by unfold saving; ring]
    exact le_add_of_nonneg_left (by positivity)
  · refine (div_le_div_of_nonneg_right (min_le_right _ _) hq'.le).trans ?_
    rw [div_le_iff₀ hq',← Real.rpow_add_one hq'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hq (by unfold saving; linarith [hν.2])

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
