import FengWangKac.BoltzmannCriticalBandPressure
import FengWangKac.BoltzmannHSEcpShadow

/-! # Translating the pressure between the fixed and moving centers -/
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

theorem shift (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (hs : 0 < s)
    (hQ : 1 ≤ Q) (ha : s ≤ Q*r) (x y : Velocity) :
    pressure f r κ y ≤ (Q+‖x-y‖/r)^κ*pressure f s κ x := by
  let R := Q+‖x-y‖/r
  have hR : 0 < R := by
    have : 0 < Q := by linarith
    unfold R
    positivity
  rw [pressure,pressure,← integral_const_mul]
  refine integral_mono (cut_int hf hk hr y) ((cut_int hf hk hs x).const_mul _) ?_
  intro v
  let d := max r ‖v-y‖
  have hd : r ≤ d := le_max_left _ _
  have hd' : 0 < d := hr.trans_le hd
  have h₁ := le_mul_of_one_le_left hd'.le hQ
  have h₂ : ‖x-y‖ ≤ ‖x-y‖/r*d := by
    simpa [hr.ne'] using mul_le_mul_of_nonneg_left hd (show 0 ≤ ‖x-y‖/r by positivity)
  have h₃ : max s ‖v-x‖ ≤ R*d := by
    have h₀ := norm_sub_le_norm_sub_add_norm_sub v y x
    rw [norm_sub_rev y x] at h₀
    unfold R
    rw [add_mul]
    exact max_le (by nlinarith [norm_nonneg (x-y)]) (by linarith [show ‖v-y‖ ≤ d from le_max_right _ _])
  have h₄ := Real.rpow_le_rpow_of_nonpos (hs.trans_le (le_max_left _ _)) h₃ (neg_nonpos.mpr hk.le)
  rw [Real.mul_rpow hR.le hd'.le,Real.rpow_neg hR.le,inv_mul_le_iff₀
    (Real.rpow_pos_of_pos hR _)] at h₄
  dsimp only [Interior.cut]
  rw [mul_left_comm _ (f v)]
  exact mul_le_mul_of_nonneg_left h₄ (hf.nonneg _)

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
