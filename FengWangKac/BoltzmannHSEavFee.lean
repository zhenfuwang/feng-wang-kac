import FengWangKac.BoltzmannHSEavBudget

/-! # Hierarchical choice of fixed angular and spatial parameters -/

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

theorem fee_eq (A L η r k ε R : ℝ) :
    H₀.fee L A η r k ε * R =
    let C := 2*k*H₀.B*H₀.ceiling*R
    C * wideCost H₀.G * A^(-ν₀) +
    C * freezingCost A H₀.G / L +
    C * near_cost L H₀.G * η^(1-ν₀) +
    (2*k*R*localizedCost H₀.γ ν₀ H₀.G L η) * ε +
    C * taperCost A H₀.G * √r := by
  dsimp only [fee, influence, farCost, minorCost]
  ring

theorem fee_small (hK : 1 ≤ K) (hk : 0 < k) (R : ℝ) (hδ : 0 < δ) :
    ∃ A L η ε : ℝ, 0 < η ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      Separation K A L r ∧ H₀.Budget L r k ε ∧ H₀.fee L A η r k ε * R ≤ δ := by
  let C := 2*k*H₀.B*H₀.ceiling*R
  have hd : 0 < δ/5 := by positivity
  obtain ⟨A,h₁,hA⟩ := ((large_cost H₀.power_pos hd
    (C*wideCost H₀.G)).and (eventually_ge_atTop (4*K))).exists
  obtain ⟨L,h₂,hL⟩ := ((large_cost zero_lt_one hd
    (C*freezingCost A H₀.G)).and (eventually_ge_atTop (16*A))).exists
  have hl : 0 < L := by linarith
  rw [Real.rpow_neg hl.le,Real.rpow_one,← div_eq_mul_inv] at h₂
  obtain ⟨η,h₃,hη⟩ := ((small_cost (by linarith [H₀.small] : 0 < 1-ν₀)
    hd (C*near_cost L H₀.G)).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  obtain ⟨ε,h₄,hε⟩ := ((small_cost zero_lt_one hd
    (2*k*R*localizedCost H₀.γ ν₀ H₀.G L η)).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  rw [Real.rpow_one] at h₄
  refine ⟨A,L,η,ε,hη,?_⟩
  filter_upwards [eventually_separated hK hA hL,H₀.eventually_budget hk hε hl,
    small_cost (by norm_num : 0 < (1:ℝ)/2) hd (C*taperCost A H₀.G)] with r hs hw h₅
  rw [← Real.sqrt_eq_rpow] at h₅
  refine ⟨hs,hw,?_⟩
  rw [H₀.fee_eq]
  exact (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans (by linarith)

end Setup
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
