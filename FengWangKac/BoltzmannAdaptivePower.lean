import FengWangKac.BoltzmannAdaptiveOuter

/-! # A quadratic bound on positive motion at one scale -/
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

theorem Growth.power (h : Growth f κ K r) (hr : 0 < r) (hr' : r ≤ 1)
    (hk : 0 < κ) (hα : 0 < α) (x : Velocity) :
    r^α * pressure f r (κ+α) x ≤ (1 + factor κ 1 α)*K := by
  have h₁ := mul_le_mul_of_nonneg_left (h.potential hr hk hα x) (Real.rpow_nonneg hr.le α)
  have h₂ : r^α ≤ K := (Real.rpow_le_one hr.le hr' hα.le).trans h.bound
  refine h₁.trans ?_
  rw [mul_add,mul_one,← mul_assoc,mul_right_comm,← Real.rpow_add hr,add_neg_cancel,
    Real.rpow_zero,one_mul,add_mul,one_mul]
  exact add_le_add h₂ (by unfold factor; exact le_of_eq (by ring))

def cost (γ ν₀ κ G H C : ℝ) :=
  nearCharge γ G H 256 1 + price G C * (2 + factor κ 1 (saving ν₀))

theorem cost_pos (hγ : VerySoft γ) (hν : 0 < ν₀) (hg : 1 ≤ G) (hC : 1 ≤ C) (H κ : ℝ) :
    0 < cost γ ν₀ κ G H C := by
  have h₁ := nearCharge_nn hγ hg H 256 1
  have h₂ := price_pos hg hC
  have h₃ := factor_pos one_pos (saving_pos hν) κ
  unfold cost
  positivity

theorem motion (hg : Charges b ν₀ G) (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hγ : VerySoft γ)
    (he : κ = -(γ+ν₀)) (hc : Growth f κ K r) (hr : 0 < r) (hr' : r ≤ 1)
    (hu : κ ≤ 3) (hQ : 4096 ≤ Q) (hP : Q^(-saving ν₀)*pressure f r κ x ≤ 1)
    (hx : Peak n (Q*r) r y f x) (hs : Slope n C) (hH : Tilt n H)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * CapMass.motion b γ f x r ≤ cost γ ν₀ κ G H C * K^2 * r^κ := by
  have hk : 0 < κ := by linarith [hγ.2,hν.2]
  have hn := (hc.watch hr x Q).near hi hc.density hg hγ hH hr
    (by norm_num : (4:ℝ) ≤ 256) le_rfl (by linarith) hx
  have h₁ : r^ν₀*r^γ*r^κ = 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,show ν₀+γ+κ = 0 by linarith,Real.rpow_zero]
  have h₂ : r^ν₀ * CapMass.drift b γ f x r (CapMass.localPairs x 256 r) ≤
      nearCharge γ G H 256 1*K^2*r^κ := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (Real.rpow_nonneg hr.le _)).trans_eq ?_
    calc
      _ = nearCharge γ G H 256 1*K^2*r^κ*(r^ν₀*r^γ*r^κ) := by unfold nearCharge; ring
      _ = _ := by rw [h₁,mul_one]
  have hp := price_pos hg.size hs.size
  have hK := hc.pos
  have h₃ := far hg hν hγ he hc hr hu hQ hx hs hi
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (hc.power hr hr' hk (saving_pos hν.1) x)
    (hP.trans hc.bound)) (show 0 ≤ price G C * (K*r^κ) by positivity)
  rw [CapMass.split_motion hi 256,mul_add]
  unfold cost
  linarith only [h₂,h₃,h₄]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
