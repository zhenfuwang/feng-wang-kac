import FengWangKac.BoltzmannHSEavScale

/-! # Budget on fixed backward windows at a differentiation point -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Setup
variable (H₀ : Setup u ν₀ X t)

include H₀ in
theorem power_pos : 0 < ν₀ := H₀.angles.exponent.1

theorem eventually_budget (hk : 0 < k) (hε : 0 < ε) (hL : 0 < L) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), H₀.Budget L r k ε := by
  have hv := H₀.power_pos
  have ht := shift_left hv (by positivity : 0 < 2*k) t
  have hq := H₀.lebesgue H₀.ceiling (lt_add_one _)
  obtain ⟨δ,hδ,he⟩ := H₀.vanish ε hε
  filter_upwards [eventually_short hv H₀.time (2*k), ht.eventually hq, ht.eventually he,
    small_cost zero_lt_one hδ L, self_mem_nhdsWithin] with r hs h₀ h₁ h₂ h₃
  rw [Real.rpow_one] at h₂
  have hh := h₁ _ ⟨mul_pos hL (mem_Ioi.mp h₃),h₂⟩
  rw [sub_sub_cancel] at h₀ hh
  exact ⟨hk,hs,h₀,hh⟩

theorem decay_small (hK : 1 ≤ K) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ k in atTop, exp (-(H₀.drag K*k))*C ≤ ε := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (H₀.drag_pos hK))).mul_const C
  rw [zero_mul] at ht
  exact ht.eventually (ge_mem_nhds hε)

theorem ratio_small (hα : α < 3) (hε : 0 < ε) :
    ∀ᶠ K in atTop, H₀.quotient/K^3 * (8*K)^α ≤ ε := by
  filter_upwards [large_cost (sub_pos.mpr hα) hε (H₀.quotient*8^α),
    eventually_ge_atTop (1:ℝ)] with K hK hK'
  have hk : 0 < K := by positivity
  rw [neg_sub,Real.rpow_sub hk,show K^(3:ℝ) = K^3 by norm_num] at hK
  rw [Real.mul_rpow (by norm_num) hk.le]
  exact le_trans (le_of_eq (by ring)) hK

end Setup
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
