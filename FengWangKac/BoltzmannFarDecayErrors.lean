import FengWangKac.BoltzmannFarDecayPowers

/-! # Absorbing near collisions, frozen coefficient errors and angular returns -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}

def Tuning.cost (w₀ : Tuning κ ν₀) (N H C G c₀ B α Y : ℝ) :=
  chargesTotal N H C G c₀ B κ ν₀ α (Y^(6*w₀.j)) (Y^w₀.k)
    (localSize w₀.n (Y^(-w₀.s)) (Y^w₀.b) κ)

theorem Tuning.absorb (w₀ : Tuning κ ν₀) (N H C G B : ℝ) (hc : 0 < c₀)
    (hl : 0 < l) (ha : 6*α = ν₀) :
    ∀ᶠ Y in atTop, w₀.cost N H C G c₀ B α Y ≤
      rate c₀ l ν₀ Y / 2 * (Y^w₀.k)^(-ν₀) * Y^(-w₀.s) := by
  let m := -3-w₀.k*ν₀-w₀.s
  let d := c₀/8^3*negative l ν₀
  have hd : 0 < d/6 := by have := negative_pos hl ν₀; unfold d; positivity
  have hE := ((Power.const (2*(52:ℝ)^w₀.n)).mul (Power.base (-w₀.s))).mul (Power.nested w₀.b κ)
  have h₁ := lower_power (((Power.const N).mul ((Power.base (6*w₀.j)).pow 6)).mul
    (((Power.const (2*H)).mul hE).pow 2)) (δ := m)
    (by unfold m; push_cast; linarith only [w₀.near]) hd
  have h₂ := lower_power (((Power.const (factor G C)).mul hE).mul
    ((Power.const (toll B κ α)).mul (Power.nested (6*w₀.j) (-α)))) (δ := m)
    (by unfold m; linarith only [w₀.discount,congrArg (fun x => w₀.j*x) ha]) hd
  have h₃ := lower_power (((Power.const (c₀/8^3*G*blurCharge)).mul
    (Power.nested w₀.k (-3-ν₀))).mul ((Power.const 2).mul hE)) (δ := m)
    (by unfold m; linarith only [w₀.gains]) hd
  filter_upwards [h₁,h₂,h₃,eventually_gt_atTop (0:ℝ)] with Y h₁ h₂ h₃ hY
  have hr : rate c₀ l ν₀ Y / 2 * (Y^w₀.k)^(-ν₀) * Y^(-w₀.s) = d/2*Y^m := by
    rw [← Real.rpow_mul hY.le,show m = -3 + w₀.k*(-ν₀) + -w₀.s by unfold m; ring,
      Real.rpow_add hY,Real.rpow_add hY,rate,Real.rpow_neg hY.le 3,Real.rpow_ofNat]
    unfold d
    ring
  rw [hr]
  exact (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by ring)

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
