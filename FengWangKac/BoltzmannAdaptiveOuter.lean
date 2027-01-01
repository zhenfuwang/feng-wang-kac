import FengWangKac.BoltzmannAdaptivePartner

/-! # Integration of the distance-dependent bound for exterior collisions -/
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

open CapMass

theorem exterior_integral (hf : Density f) (hr : 0 < r) (hd : r ≤ d)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (x : Velocity) :
    (∫ w in (closedBall x d)ᶜ, ‖x-w‖^(γ+ν₀)*f w) ≤ pressure f r κ x :=
  (outer_eq he f x d).trans_le (exterior hf hk hr hd x).le

theorem saving_pos (hν : 0 < ν₀) : 0 < saving ν₀ := div_pos hν (by norm_num)

theorem far (hg : Charges b ν₀ G) (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hγ : VerySoft γ)
    (he : κ = -(γ+ν₀)) (hc : Growth f κ K r) (hr : 0 < r) (hu : κ ≤ 3) (hQ : 4096 ≤ Q)
    (hx : Peak n (Q*r) r y f x) (hs : Slope n C)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * CapMass.drift b γ f x r (localPairs x 256 r)ᶜ ≤
      price G C * (K*r^κ) * (r^(saving ν₀)*pressure f r (κ+saving ν₀) x +
        Q^(-saving ν₀)*pressure f r κ x) := by
  have hf := hc.density
  have hk : 0 < κ := by linarith [hγ.2,hν.2]
  have hQ' : 0 < Q := by linarith
  have hK := hc.pos
  have hp := price_pos hg.size hs.size
  have hd : r ≤ 256*r := by linarith
  have hζ := saving_pos hν.1
  have h₁ := potential_int hf (hr.trans_le hd)
    (show γ+ν₀-saving ν₀ ≤ 0 by linarith) x
  have h₂ := potential_int hf (hr.trans_le hd) (show γ+ν₀ ≤ 0 by linarith) x
  have h₃ := outer_int hi
  have h₄ : (∫ w in (closedBall x (256*r))ᶜ, ‖x-w‖^(γ+ν₀-saving ν₀)*f w) ≤
      pressure f r (κ+saving ν₀) x := by
    rw [sub_eq_add_neg]
    exact exterior_integral hf hr hd (add_pos hk hζ) (by linarith) x
  have h₅ := exterior_integral hf hr hd hk he x
  rw [far_eq hi 256]
  unfold CapMass.test
  rw [Frozen.outer_eq hi,← integral_const_mul]
  refine (integral_mono_ae (h₃.integrableOn.const_mul _)
    (((h₁.const_mul (r^(saving ν₀))).add (h₂.const_mul (Q^(-saving ν₀)))).const_mul
      (price G C * (K*r^κ))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hw
    rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hw
    exact exterior_partner hg hν hγ he hc hr hu hQ hx hs hw.le
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (h₁.const_mul _) (h₂.const_mul _),
    integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity))
    (mul_le_mul_of_nonneg_left h₅ (by positivity))) (by positivity)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
