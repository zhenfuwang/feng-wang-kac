import FengWangKac.BoltzmannHSEavFee

/-! # Contracting the cone recurrence at every exponent below dimension three -/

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

structure Choice (α K k R : ℝ) : Prop where
  broad : 1 ≤ K
  window : 1 ≤ k
  scale : 2 ≤ (8*K)^ν₀
  large : 0 < R
  small : R ≤ 1
  step : ∀ r ∈ Ioc 0 R, ∃ A L η ε : ℝ,
    0 < η ∧ Separation K A L r ∧ H₀.Budget L r k ε ∧
    H₀.residual K L A η r k ε 1 * (8*K)^α ≤ 3/4

theorem choice (hα : α < 3) : ∃ K k R : ℝ, H₀.Choice α K k R := by
  have hc : 0 < (1:ℝ)/4 := by norm_num
  obtain ⟨K,hQ,hK,hv⟩ := ((H₀.ratio_small hα hc).and
    ((eventually_ge_atTop (1:ℝ)).and ((tendsto_rpow_atTop H₀.power_pos).eventually
    (eventually_ge_atTop 2)))).exists
  have hv' : 2 ≤ (8*K)^ν₀ := hv.trans (Real.rpow_le_rpow (by linarith)
    (by linarith) H₀.power_pos.le)
  obtain ⟨k,hD,hk⟩ := ((H₀.decay_small hK hc ((8*K)^α)).and
    (eventually_ge_atTop (1:ℝ))).exists
  obtain ⟨A,L,η,ε,hη,he⟩ := H₀.fee_small hK (zero_lt_one.trans_le hk) ((8*K)^α) hc
  obtain ⟨R,hR,hR'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨K,k,min R 1,hK,hk,hv',lt_min hR zero_lt_one,min_le_right _ _,?_⟩
  intro r hr
  obtain ⟨hs,hw,hF⟩ := hR' (show r ∈ Ioc 0 R from ⟨hr.1,hr.2.trans (min_le_left _ _)⟩)
  refine ⟨A,L,η,ε,hη,hs,hw,?_⟩
  rw [residual,mul_one,add_mul,add_mul]
  exact (add_le_add (add_le_add hQ hD) hF).trans (by norm_num)

end Setup
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
