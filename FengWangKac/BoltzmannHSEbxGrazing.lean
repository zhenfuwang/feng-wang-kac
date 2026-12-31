import FengWangKac.BoltzmannHSEbwPlan

/-! # Power accounting for the near and frozen contact errors -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Plan
variable (Δ : Plan ν₀)
def need (δ : ℝ) := 3+δ+(Δ.gain+Δ.e)

theorem power_freezing (G : ℝ) :
    Power (fun r => freezingCost (Δ.split r) G) (-5*Δ.a) := by
  have hp := Power.base (-Δ.a)
  have hc := Power.const
  convert (((((hc 5120).mul (((hc 8).mul hp).pow 3)).mul (hc 11264)).mul hp).mul
    (hc G)).mul hp using 1
  ring

theorem power_taper (G : ℝ) :
    Power (fun r => taper (Δ.split r) G) (-Δ.a) := by
  convert ((Power.const 56).mul (Power.base (-Δ.a))).mul (Power.const G) using 1
  ring

theorem power_near (G : ℝ) :
    Power (fun r => near_cost (Δ.range r) G) (-3*Δ.d) := by
  have hp := Power.base (-Δ.d)
  have hc := Power.const
  convert ((hc 5120).mul (((hc 16).mul hp).pow 3)).mul (hc G) using 1
  ring

theorem power_amount (M : ℝ) :
    Power (fun r => amount M 3 ν₀ (Δ.range r) r)
      (-Δ.d*(2-2*ν₀)+1-ν₀) := by
  have h₀ := (Power.const 17).mul (Power.base (-Δ.d))
  have h₁ := power_nested h₀ (by simp) (3-(1+2*ν₀))
  convert ((Power.const (invCost M 3 (1+2*ν₀))).mul h₁).mul
    (Power.base (3-2-ν₀)) using 1
  ring

theorem order_grazing (hd : δ ≤ 1/2) (G M : ℝ) :
    Order (fun r => grazingAllowance ν₀ G (Δ.split r) (Δ.range r) r Δ.ξ M) (Δ.need δ) := by
  have hq := (Order.nat 3).left (quota M)
  have hn := Order.of_power ((Δ.power_near G).mul (Δ.power_amount (quota M)))
  have hf := Order.of_power (Δ.power_freezing G)
  have ht := Order.of_power (Δ.power_taper G)
  have h₁ := (hn.mul hq).relax (δ := Δ.need δ) (by
    unfold need
    push_cast
    linarith [Δ.near,mul_pos Δ.dpos Δ.positive])
  have h₂ := (((hf.mul hq).mul (Order.base Δ.ξ)).right (allowance M (2+ν₀+Δ.ξ))).relax
    (δ := Δ.need δ) (by unfold need; push_cast; linarith [Δ.frozen])
  have h₃ := (((ht.mul Order.linear).mul hq).right (allowance M (2+ν₀))).relax
    (δ := Δ.need δ) (by unfold need; push_cast; linarith [Δ.near,Δ.positive,Δ.distant,Δ.dpos])
  exact h₁.add (h₂.add h₃)

end Plan
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
