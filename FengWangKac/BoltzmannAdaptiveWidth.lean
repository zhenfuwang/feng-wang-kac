import FengWangKac.BoltzmannAdaptiveTransport

/-! # A localization width polynomial in the terminal pressure -/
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

theorem transport (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hB : 1 ≤ B) (hK : 1 ≤ K)
    (hε : 0 < ε) (hN : 4096 ≤ N)
    (h₀ : 32*B ≤ N) (h₁ : 32*B*(factor κ K 1*L) ≤ N)
    (h₂ : (32*B*factor κ K (saving ν₀/4)*(K/ε)^(saving ν₀/4))^2 ≤ N) :
    ∃ Q, N ≤ Q ∧ Transport κ ν₀ K B ε L N Q (N/(32*B)) := by
  let Q := N^(2/saving ν₀)
  have hs := saving_pos hν.1
  have hu : saving ν₀ ≤ 2 := by unfold saving; linarith [hν.2]
  have hb := zero_lt_one.trans_le hB
  have hk := zero_lt_one.trans_le hK
  have hn : 1 ≤ N := by linarith
  have hn' := zero_lt_one.trans_le hn
  have hQ : N ≤ Q := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn ((one_le_div hs).mpr hu)
  have hQ' := hn'.trans_le hQ
  refine ⟨Q,hQ,hN.trans hQ, (mul_div_cancel₀ _ (by positivity : 32*B ≠ 0)).symm,
    (one_le_div (by positivity)).mpr h₀,?_,?_,(le_div_iff₀' (by positivity)).mpr h₁⟩
  · unfold Q
    rw [← Real.rpow_mul hn'.le,div_mul_cancel₀ _ hs.ne']
    norm_num
  · have h₃ : (Q^(saving ν₀/4))^2 = N := by
      unfold Q
      rw [← Real.rpow_natCast,← Real.rpow_mul hn'.le,← Real.rpow_mul hn'.le]
      push_cast
      rw [show 2/saving ν₀*(saving ν₀/4)*2 = 1 by field_simp; norm_num,Real.rpow_one]
    rw [Real.mul_rpow (by positivity : 0 ≤ K/ε) hQ'.le,le_div_iff₀' (by positivity)]
    apply le_of_sq_le_sq _ hn'.le
    rw [← mul_assoc,← mul_assoc,mul_pow,h₃,sq N]
    exact mul_le_mul_of_nonneg_right h₂ hn'.le

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
