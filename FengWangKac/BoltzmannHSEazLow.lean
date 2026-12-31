import FengWangKac.BoltzmannHSEazHomogeneous

/-! # Spatial and angular errors are of higher order than the required gain -/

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


namespace Layout
variable (Δ : Layout ν₀)

theorem fee_low (H₀ : Setup u ν₀ X t) (M : ℝ) :
    LowerOrder (fun r => H₀.fee (Δ.range r) (Δ.split r) (Δ.inner r)
      r (Δ.wait r) (Δ.bound M r)) (15*Δ.δ/4) := by
  have hf := Δ.power_factor H₀
  have hc := Power.const
  let τ := 15*Δ.δ/4
  have h₁ := ((hf.mul (hc (wideCost H₀.G))).mul
    (Power.nested (-Δ.a) (-ν₀))).small (δ := τ) (by unfold τ; linarith [Δ.wide])
  have h₂ := ((hf.mul (Δ.power_freezing H₀.G)).div
    (Power.base (-Δ.d))).small (δ := τ) (by unfold τ; linarith [Δ.freezing])
  have h₃ := ((hf.mul (Δ.power_near H₀.G)).mul
    (Power.nested Δ.c (1-ν₀))).small (δ := τ) (by unfold τ; linarith [Δ.near])
  have h₄ := (((((hc 2).mul (Power.base (-Δ.e))).mul (hc 1)).mul
    (Δ.power_localized H₀)).mul (Δ.power_bound M)).small (δ := τ)
    (by unfold τ; linarith [Δ.localized])
  have h₅ := ((hf.mul (Δ.power_taper H₀.G)).mul Power.root).small (δ := τ)
    (by unfold τ; linarith [Δ.taper])
  intro ε hε
  filter_upwards [((((h₁.add h₂).add h₃).add h₄).add h₅) ε hε] with r hr
  rw [← mul_one (H₀.fee _ _ _ _ _ _),H₀.fee_eq]
  exact hr

theorem residual_low (H₀ : Setup u ν₀ X t) (M : ℝ) :
    LowerOrder (fun r => H₀.residual (Δ.band r) (Δ.range r) (Δ.split r) (Δ.inner r)
      r (Δ.wait r) (Δ.bound M r) (8/Δ.band r)) (15*Δ.δ/4) := by
  have hk := Power.base (-Δ.δ)
  have h₁ := (((Power.const H₀.quotient).div (hk.pow 3)).mul
    ((Power.const 8).div hk)).small (δ := 15*Δ.δ/4) (by push_cast; linarith [Δ.positive])
  exact (h₁.add (H₀.suppression Δ.suppress _)).add (Δ.fee_low H₀ M)

theorem levy_low (H₀ : Setup u ν₀ X t) :
    LowerOrder (fun r => H₀.levy (Δ.wait r) * r^(3+ν₀)) (3+Δ.δ/4) := by
  have hc := Power.const
  exact (((((hc 2).mul (Power.base (-Δ.e))).mul
    (hc (source H₀.G H₀.B))).mul (hc H₀.ceiling)).mul (Power.base (3+ν₀))).small
      (by linarith [Δ.levy])

end Layout
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
