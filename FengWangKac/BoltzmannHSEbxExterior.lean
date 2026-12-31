import FengWangKac.BoltzmannHSEbxGrazing

/-! # Strict power gain for both angular translation errors -/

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
theorem order_remote (hd : δ ≤ 1/2) (G B M : ℝ) :
    Order (fun r => remoteAllowance ν₀ G r B M) (Δ.need δ) := by
  have h₁ := (Order.base ν₀).mul ((Order.nat 2).left (slabCost G 1))
  have h₂ := Order.root.add (((Order.root.left 16).left B).left 16)
  have h₃ := (((Order.linear.left 16).left B).left 16).relax
    (by norm_num : (1:ℝ)/2 ≤ 1)
  have h₄ := Order.linear.right M
  exact (h₁.mul ((h₂.mul h₄).add (h₃.mul h₄))).relax (by
    unfold need
    push_cast
    linarith [Δ.time])

theorem order_coefficient (M : ℝ) :
    Order (fun r => coefficient ν₀ (Δ.split r) M r) (3+Δ.a*ν₀) := by
  have h₀ := (Power.base (-Δ.a)).div (Power.const 2)
  have h₁ := power_nested h₀ (by simp) (-ν₀)
  convert ((Order.nat 3).left (64*bulk*M)).mul (Order.of_power h₁) using 1
  ring

theorem order_delta (G D : ℝ) :
    Order (fun r => deltaCost G D (Δ.range r)) (-Δ.d) := by
  have h₀ : -Δ.d ≤ 0 := neg_nonpos.mpr Δ.dpos.le
  exact ((Order.const (8*D)).relax h₀).add
    (((Order.base (-Δ.d)).add ((Order.const 1).relax h₀)).right G)

theorem order_compact (hd : δ ≤ 1/2) (G D M κ : ℝ) :
    Order (fun r => compactAllowance ν₀ G D (Δ.range r) (Δ.split r)
      M δ Δ.ξ κ r) (Δ.need δ) := by
  have h₁ := ((Δ.order_delta G D).mul
    ((Order.base Δ.ξ).right (allowance M (2+ν₀+Δ.ξ)))).relax
      (show δ ≤ -Δ.d+Δ.ξ by linarith [Δ.radial,Δ.raise,Δ.epos])
  have h₂ := (Order.base δ).right (allowance M (2+ν₀))
  have h₃ := ((Order.base δ).left (M/κ)).right (allowance M (2+ν₀))
  have h₄ := (Order.linear.right M).relax (show δ ≤ 1 by linarith)
  exact ((Δ.order_coefficient M).mul
    (h₁.add ((h₂.add (h₃.add h₄)).left G))).relax (by unfold need; linarith [Δ.local_increment])

end Plan
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
