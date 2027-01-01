import FengWangKac.BoltzmannAdaptiveWindow

/-! # Dilation estimates using only bounds at and above the larger radius -/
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

theorem strip (h : LocalBounds κ ν₀ γ G H M B τ B₀ P δ Q R α)
    (hm : ∀ z ∈ Icc s T, Growth (u z) κ M a) (hw : Window u κ ν₀ τ B₀ T)
    (hk : 0 < κ) (hb : 1 ≤ B₀) (hQ : 1 ≤ Q) (hR : 1 ≤ R)
    (ha : 0 < a) (ht : t ≤ T) (hs : s ≤ t-δ*a^ν₀)
    (hs' : 0 ≤ s) (hc : T-(t-δ*a^ν₀) ≤ a^ν₀/4)
    (hy : pressure (u t) a κ y ≤ B) :
    Strip u κ P Q R a y (t-δ*a^ν₀) t := by
  have hδ := h.positive
  have ht' : t-δ*a^ν₀ ≤ t := sub_le_self _ (by positivity)
  have hd : t-(t-δ*a^ν₀) ≤ τ*a^ν₀ := by
    rw [sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right h.duration (by positivity)
  intro z hz x hx
  have hf := hm z (Icc_subset_Icc hs ht hz)
  have h₁ := hw _ _ (hs'.trans hs) ht a ha hc hd y z hz t ⟨ht',le_rfl⟩
  have h₂ : pressure (u z) a κ y ≤ B₀*(1+B) :=
    (le_add_of_nonneg_left zero_le_one).trans (h₁.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) (zero_le_one.trans hb)))
  rw [← mul_assoc] at hx
  exact (hf.spatial hk h.power ha (one_le_mul_of_one_le_of_one_le hQ hR) h₂ hx).trans h.spatial

theorem Growth.envelope (hm : Growth f κ M (R*r)) (hr : 0 < r)
    (hR : 1 ≤ R) (hp : M ≤ P) (x : Velocity) :
    sample (CapMass.cap r) f x ≤ remoteSize P R κ*r^κ := by
  have hR' := zero_lt_one.trans_le hR
  have ha := mul_pos hR' hr
  refine (CapMass.sample_mono hm.density hr (le_mul_of_one_le_left hr.le hR) x).trans
    ((hm.cap ha x).trans ?_)
  rw [remoteSize,mul_assoc,← Real.mul_rpow hR'.le hr.le]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
