import FengWangKac.BoltzmannSpatialFloorComparison

/-! # Preserving a positive core without a common Gaussian lower bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}

/-- An interior lower bound persists for a common time even with no
common control of the lower tails. -/
theorem core (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hG : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 K 2) (hK : 1 ≤ K)
    (hc : 0 < c₀) (hi : ∀ v, ‖v‖ ≤ 16 → c₀ ≤ u 0 v)
    (ht : t ∈ Icc (0:ℝ) T) (ht' : (fee b K+1)*t ≤ 1/4) (hv : ‖v‖ ≤ 10) :
    c₀/4 ≤ u t v := by
  have hp := fee_pos b hK
  let d := (fee b K+1)*c₀
  have hh : c₀ * Spread.cap 16 v ≤ u t v + d*t := by
    refine compare_cap (H := fun _ => c₀) (restrict_solution hu ht) hb hγ
      le_rfl ht.1 (by norm_num) le_rfl (by unfold d; positivity)
      (fun y => hasDerivAt_const y _) (fun _ _ => hc.le) (fun w => ?_) ?_ v
    · rw [mul_zero,add_zero]
      rcases le_total ‖w‖ 16 with hw|hw
      · exact (mul_le_of_le_one_right hc.le (Spread.cap_le _ _)).trans (hi w hw)
      rw [Spread.cap_zero (by norm_num) hw,mul_zero]
      exact ((hu.slice 0 (left_mem_Icc.mpr hu.time)).density.pos _).le
    intro s hs w _ hw
    have hs' := Icc_subset_Icc_right ht.2 hs
    have he := collision hw (hu.slice s hs') hb hγ (hG s hs') hK
    unfold d
    linarith only [he,hc]
  have he : 1/2 ≤ Spread.cap 16 v := by
    rw [Spread.cap_eq (by norm_num) (by linarith)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  unfold d at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ht' hc.le,mul_le_mul_of_nonneg_left he hc.le]

end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
