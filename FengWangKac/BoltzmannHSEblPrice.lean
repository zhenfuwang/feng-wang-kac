import FengWangKac.BoltzmannHSEblOrders

/-! # Small signed error and attenuation uniformly inside a patch -/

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

theorem remote_low (Δ : Layout ν₀) (B G C : ℝ) :
    LowerOrder (fun r => Δ.wait r *
      (farCost ν₀ B G (Δ.range r) (Δ.split r) r * C)) (15*Δ.δ/4) := by
  have hf := ((Power.base (-Δ.e)).mul (Power.const B)).mul (Power.const C)
  let τ := 15*Δ.δ/4
  have h₁ := ((hf.mul (Δ.power_freezing G)).div
    (Power.base (-Δ.d))).small (δ := τ) (by unfold τ; linarith [Δ.freezing])
  have h₂ := ((hf.mul (Δ.power_taper G)).mul Power.root).small (δ := τ)
    (by unfold τ; linarith [Δ.taper])
  have h₃ := ((hf.mul (Power.const (wideCost G))).mul
    (Power.nested (-Δ.a) (-ν₀))).small (δ := τ) (by unfold τ; linarith [Δ.wide])
  intro ε hε
  filter_upwards [((h₁.add h₂).add h₃) ε hε] with r hr
  refine le_trans (le_of_eq ?_) hr
  unfold farCost minorCost Layout.wait Layout.split Layout.range
  ring

variable (Δ : Layout ν₀) (H₀ : Patch u ν₀ X Δ.α t τ)

theorem error_low :
    LowerOrder (fun r => Δ.wait r * H₀.priceAt (Δ.range r) (Δ.split r) r)
      (15*Δ.δ/4) := by
  have h₁ := spent_low H₀.base.power_pos H₀.base.small Δ H₀.M H₀.base.G
  have h₂ := remote_low Δ H₀.base.B H₀.base.G (allowance H₀.base.B H₀.M Δ.α ν₀)
  intro ε hε
  filter_upwards [(h₁.add h₂) ε hε] with r hr
  simpa only [Patch.priceAt,signedPrice,mul_add] using hr

theorem damped_low :
    LowerOrder (fun r => H₀.remainder (Δ.band r) (Δ.split r) (Δ.range r) (Δ.wait r) r)
      (15*Δ.δ/4) := by
  have hk := Power.base (-Δ.δ)
  have h₁ := (((Power.const H₀.base.quotient).div (hk.pow 3)).mul
    ((Power.const 8).div hk)).small (δ := 15*Δ.δ/4) (by push_cast; linarith [Δ.positive])
  exact (h₁.add (H₀.base.suppression Δ.suppress _)).add (error_low Δ H₀)

theorem forcing_low :
    LowerOrder (fun r => Δ.wait r * H₀.sourceAt * r^(3+ν₀)) (3+Δ.δ/4) :=
  (((Power.base (-Δ.e)).mul (Power.const H₀.sourceAt)).mul (Power.base (3+ν₀))).small
    (by linarith [Δ.levy])

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
