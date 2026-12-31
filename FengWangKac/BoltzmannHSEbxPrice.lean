import FengWangKac.BoltzmannHSEbxExterior

/-! # The compact Hölder drift budget is lower order after waiting -/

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
theorem order_reserve (hd : δ ≤ 1/2) (G M κ : ℝ) :
    Order (fun r => κ*(Δ.band r)^(-ν₀)*G*cost M δ (Δ.band r) r) (Δ.need δ) := by
  have hk := Power.base (-Δ.k)
  have hp := ((Power.const 7).mul hk).mul Power.linear
  have h₀ := power_nested hp (by simp) δ
  have h₁ := (Order.of_power (Power.nested (-Δ.k) (-ν₀))).left κ
  have h₂ := Order.of_power ((Power.const 8).div hk)
  have h₃ := (Order.nat 3).left (π*4/3)
  have h₄ := (Order.of_power h₀).left M
  exact ((h₁.right G).mul ((h₂.mul (h₃.mul h₄)).left (π*4/3*6^3))).relax (by
    unfold need
    push_cast
    linarith [Δ.reserve,mul_le_mul_of_nonneg_left hd Δ.first.le])

def bill (G D B M δ κ r : ℝ) :=
  |budget ν₀ G D B M δ Δ.ξ κ (Δ.band r) (Δ.split r) (Δ.range r) r|

theorem order_bill (hd : δ ≤ 1/2) (G D B M κ : ℝ) :
    Order (Δ.bill G D B M δ κ) (Δ.need δ) :=
  (((Δ.order_grazing hd G M).add
    ((Δ.order_compact hd G D M κ).add (Δ.order_remote hd G B M))).add
      (Δ.order_reserve hd G M κ)).absolute

theorem bill_low (hd : δ ≤ 1/2) (hε : ε ≤ δ+Δ.gain/2) (G D B M κ : ℝ) :
    LowerOrder (fun r => Δ.wait r * Δ.bill G D B M δ κ r) (3+ε) :=
  ((Order.base (-Δ.e)).mul (Δ.order_bill hd G D B M κ)).small
    (by unfold need; linarith [Δ.raise])

theorem total_low (H₀ : Setup u ν₀ X t) (hd : δ ≤ 1/2) (hε : ε ≤ δ+Δ.gain/2) (M : ℝ) :
    LowerOrder (fun r => exp (-(H₀.drag (Δ.band r)*Δ.wait r)) +
      Δ.wait r * Δ.bill H₀.G H₀.D H₀.B M δ H₀.κ r) (3+ε) :=
  (H₀.suppression Δ.suppress _).add (Δ.bill_low hd hε _ _ _ _ _)

end Plan
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
