import FengWangKac.BoltzmannAdaptiveDamping

/-! # Widening the cutoff at large pressure without spoiling dissipation -/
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

variable {Q₀ : ℝ}

theorem widen (h : Scales G H K ν₀ J ξ A L Q₀ c) (hg : 0 ≤ G) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hν : 0 < ν₀) (hQ : Q₀ ≤ Q) :
    Scales G H K ν₀ J ξ A L Q c := by
  refine ⟨h.large,h.cover,h.far,h.focus.trans hQ,h.discount,le_trans ?_ h.absorb⟩
  have ha := h.large
  have h₀ : 0 < Q₀ := by linarith [h.far,h.focus]
  unfold InteriorTrace.fee
  refine sub_le_sub (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h₀ hQ (neg_nonpos.mpr hν.le)) (by positivity)))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) h₀ hQ)
      (by positivity))) le_rfl

theorem at_peak (hm : Growth f κ K r) (hQ : 1 ≤ Q) (hr : 0 < r) (hε : 0 < ε)
    (hn : 1 ≤ n) (hx : Peak n (Q*r) r y f x) (hz : ε*r^κ ≤ maximum n (Q*r) r y f) :
    ε/K ≤ shade n (Q*r) y x ∧ ‖x-y‖ ≤ (K/ε*Q)*r ∧
      ε*r^κ ≤ sample (CapMass.cap r) f x := by
  have ha := mul_pos (zero_lt_one.trans_le hQ) hr
  have hz' := shade_pos ha n x y
  rw [hx.eq] at hz
  have h₁ := hz.trans (focused_le hm.density ha n r x y)
  have h₂ : ε/K ≤ shade n (Q*r) y x := by
    rw [div_le_iff₀ hm.pos]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr κ)
    rw [mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left (hm.cap hr x) hz'.le)
  refine ⟨h₂,?_,h₁⟩
  have h₃ := (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans (shade_decay ha hn x y)
  rw [div_mul_eq_mul_div,div_le_iff₀ hm.pos] at h₃
  rw [mul_assoc,div_mul_eq_mul_div,le_div_iff₀ hε]
  linarith only [h₃]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
