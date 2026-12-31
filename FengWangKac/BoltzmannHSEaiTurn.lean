import FengWangKac.BoltzmannHSEahNear

/-! # A near-identity coupling for grazing velocity increments -/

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

theorem turn_error {U : Orthogonal} (hh : ∀ σ : Direction,
    ‖U σ - (σ:Velocity)‖ ≤ K) (z : Velocity) :
    ‖U z-z‖ ≤ K*‖z‖ := by
  have he : speed (z,0) • (incoming (z,0) : Velocity) = z := by
    rw [Boltzmann.relative_eq,relative,sub_zero]
  conv_lhs => rw [← he]
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg (speed_nonneg _)]
  have ht := mul_le_mul_of_nonneg_left (hh (incoming (z,0))) (speed_nonneg (z,0))
  exact ht.trans_eq (by rw [speed,relative,sub_zero,mul_comm])

theorem coupling (p q : Pair) :
    ∃ U : Orthogonal, U (incoming p) = (incoming q : Velocity) ∧
    ∀ σ : Direction, ‖shift q (turn U σ) - shift p σ‖ ≤
      5 * ‖relative q-relative p‖ * bend (incoming p) σ := by
  obtain ⟨U,hU,hh⟩ := near_turn (incoming p) (incoming q)
  refine ⟨U,hU,fun σ => ?_⟩
  let y := (σ:Velocity) - (incoming p:Velocity)
  have hy : ‖y‖ ≤ bend (incoming p) σ := by
    unfold y
    rw [norm_sub_rev]
    exact Fisher.Weighted.chord_le_angle _ _
  have hz : shift q (turn U σ) - shift p σ =
      ((speed q-speed p)/2) • U y + (speed p/2) • (U y-y) := by
    unfold y
    rw [shift,shift,map_sub,hU]
    change _ • (U σ - _) - _ = _
    module
  have hs : |speed q-speed p| ≤ ‖relative q-relative p‖ := abs_norm_sub_norm_le _ _
  rw [hz]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,U.norm_map,Real.norm_eq_abs,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2),Real.norm_of_nonneg (div_nonneg (speed_nonneg _) two_pos.le)]
  have h₁ := mul_le_mul_of_nonneg_left (turn_error hh y) (speed_nonneg p)
  have h₂ := mul_le_mul_of_nonneg_right (incoming_gap p q) (norm_nonneg y)
  rw [norm_sub_rev (relative p)] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hs (norm_nonneg y),
    mul_le_mul_of_nonneg_left hy (norm_nonneg (relative q-relative p)),
    mul_nonneg (norm_nonneg (relative q-relative p)) (norm_nonneg y)]

theorem couple (v x w : Velocity) :
    ∃ U : Orthogonal, U (incoming (x,w)) = (incoming (v,w) : Velocity) ∧
    ∀ σ : Direction, ‖shift (v,w) (turn U σ) - shift (x,w) σ‖ ≤
      5 * ‖v-x‖ * bend (incoming (x,w)) σ := by
  simpa only [relative,sub_sub_sub_cancel_right] using coupling (x,w) (v,w)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
