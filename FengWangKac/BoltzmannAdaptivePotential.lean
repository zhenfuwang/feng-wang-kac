import FengWangKac.BoltzmannAdaptiveRatio

/-! # Summable radial errors above the current scale -/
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

theorem Growth.shell (h : Growth f κ K r) (hr : 0 < r) (hk : 0 < κ) (hα : 0 < α)
    (y : Velocity) :
    pressure f r (κ+α) y - pressure f (2*r) (κ+α) y ≤
      2*K*(4:ℝ)^κ*r^(-α) := by
  have hf := h.density
  have hk' := add_pos hk hα
  have hr' : 0 < 4*r := by positivity
  have hi := (cut_int hf hk' hr y).sub (cut_int hf hk' (show 0 < 2*r by positivity) y)
  have hh := integral_mono hi (((CapMass.probe_cap hr').int hf y).const_mul (2*r^(-(κ+α))))
    (cut_change hf hk' hr y)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (cut_int hf hk' hr y) (cut_int hf hk' (show 0 < 2*r by positivity) y),
    integral_const_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left ((h.above (by linarith : r ≤ 4*r)).cap hr' y)
    (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,neg_add,Real.rpow_add hr (-κ),
    Real.rpow_neg hr.le]
  field_simp

theorem Growth.potential (h : Growth f κ K r) (hr : 0 < r) (hk : 0 < κ) (hα : 0 < α)
    (y : Velocity) :
    pressure f r (κ+α) y ≤ 1 + factor κ K α*r^(-α) := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 2)
  have hi' := (div_lt_iff₀ hr).mp hi
  clear hi
  induction i generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hi'
    exact (pressure_large h.density hi'.le (add_pos hk hα) y).trans
      (le_add_of_nonneg_right (mul_nonneg (factor_pos h.pos hα κ).le (by positivity)))
  | succ i ih =>
    rw [pow_succ,mul_assoc] at hi'
    have h₁ := ih (h.above (by linarith : r ≤ 2*r)) (by positivity) hi'
    have h₂ := factor_step hα one_pos hr K κ
    simp only [one_div,Real.inv_rpow (by positivity : 0 ≤ 2*r),Real.inv_rpow hr.le,
      ← Real.rpow_neg (by positivity : 0 ≤ 2*r),← Real.rpow_neg hr.le] at h₂
    linarith only [h₁,h₂,h.shell hr hk hα y]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
