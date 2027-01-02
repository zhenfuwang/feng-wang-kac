import FengWangKac.BoltzmannLandingLower
import FengWangKac.BoltzmannLandingRatio

/-! # Uniform quadratic comparison of angular gains into nested balls -/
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

theorem compare (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hd : 0 < spd p) (hr : 0 < r) (ha : 128*r ≤ a) (hu : 4*a ≤ R)
    (hx : ‖x-y‖ ≤ R/4) :
    (∫ σ, entry b x r (a/spd p) p σ ∂surface) ≤
      cost l D ν₀ *(r/a)^2 * ∫ σ, entry b y R ((a/spd p)/4) p σ ∂surface := by
  by_cases h : ∃ σ, entry b x r (a/spd p) p σ ≠ 0
  · obtain ⟨σ₀,h₀⟩ := h
    have ha₀ : 0 < a := by linarith
    have ht := lt_trans (by positivity : 0 < a/spd p) (impact h₀ hr).1
    exact (small hb hg hd hr ha h₀).trans (ratio ht hr ha₀ hd hb.upper_pos ν₀ l
      (large hb hg hd hr ha hu hx h₀))
  push Not at h
  simp only [h,integral_zero]
  exact mul_nonneg (mul_nonneg (cost_pos hb.lower_pos hb.upper_pos ν₀).le (sq_nonneg _))
    (integral_nonneg (entry_nonneg _ _ _ _ _))

theorem distance (hd : 2*r ≤ ‖x-w‖)
    (h : ‖(outgoing (v,w) σ).1-x‖ ≤ r) : ‖x-w‖/2 ≤ spd (v,w) := by
  have hh := norm_sub_le_norm_sub_add_norm_sub x (outgoing (v,w) σ).1 w
  rw [norm_sub_rev x (outgoing (v,w) σ).1,median_output,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (speed_nonneg _)] at hh
  rw [median_output] at h
  have hm : ‖median (incoming (v,w)) σ‖ ≤ 1 := by
    have hv := norm_add_le (incoming (v,w):Velocity) (σ:Velocity)
    rw [unit_norm,unit_norm] at hv
    rw [median,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    linarith
  linarith only [h,hh,hd,mul_le_of_le_one_right (speed_nonneg (v,w)) hm]

theorem compare_far (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hr : 0 < r) (ha : 128*r ≤ a) (hu : 4*a ≤ R)
    (hx : ‖x-y‖ ≤ R/4) (hd : 2*r ≤ ‖x-w‖) :
    (∫ σ, entry b x r (2*a/‖x-w‖) (v,w) σ ∂surface) ≤
      cost l D ν₀ *(r/a)^2 * ∫ σ, entry b y R ((a/spd (v,w))/4) (v,w) σ ∂surface := by
  by_cases h : ∃ σ, entry b x r (2*a/‖x-w‖) (v,w) σ ≠ 0
  · obtain ⟨σ₀,h₀⟩ := h
    have ha₀ : 0 < a := by linarith
    have h₁ := distance hd (impact h₀ hr).2.2
    have h₂ : 0 < ‖x-w‖ := by linarith
    have h₃ : 0 < spd (v,w) := by linarith
    have hs : a/spd (v,w) ≤ 2*a/‖x-w‖ := by
      rw [div_le_div_iff₀ h₃ h₂]
      linarith only [mul_le_mul_of_nonneg_left h₁ ha₀.le]
    refine le_trans (integral_mono (entry_int hg hr (by positivity) x (v,w))
      (entry_int hg hr (by positivity) x (v,w)) ?_) (compare hb hg h₃ hr ha hu hx)
    intro σ
    by_cases hh : 2*a/‖x-w‖ < bend (incoming (v,w)) σ
    · rw [entry,entry,wide,wide,if_pos hh,if_pos (hs.trans_lt hh)]
    rw [entry,wide,if_neg hh,zero_mul]
    exact entry_nonneg _ _ _ _ _ _
  push Not at h
  simp only [h,integral_zero]
  exact mul_nonneg (mul_nonneg (cost_pos hb.lower_pos hb.upper_pos ν₀).le (sq_nonneg _))
    (integral_nonneg (entry_nonneg _ _ _ _ _))

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
