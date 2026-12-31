import FengWangKac.BoltzmannFocusExponents

/-! # The combined error is lower order than the damping at the threshold -/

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

variable (w₀ : Indices κ ν₀)

def Indices.cost (N H C G c₀ P ρ : ℝ) :=
  errorSum N H C G c₀ P ν₀ (ρ^(-w₀.ℓ)) (ρ^(-w₀.j)) (ρ^(-w₀.k)) (ρ^(-w₀.q))
    (localSize w₀.n (ρ^w₀.m) (ρ^(-1:ℝ)) κ) (remoteSize P (ρ^(-1:ℝ)) κ)

theorem Indices.small_costs (N H C G c₀ P : ℝ) :
    LowerOrder (w₀.cost N H C G c₀ P) (w₀.k*ν₀+w₀.m) := by
  let d := w₀.k*ν₀+w₀.m
  have hl := ((Power.const (2*(52:ℝ)^w₀.n)).mul (Power.base w₀.m)).mul (Power.nested (-1) κ)
  have hu := (Power.const P).mul (Power.nested (-1) κ)
  have h₁ := (((Power.const N).mul ((Power.base (-w₀.ℓ)).pow 6)).mul
    (((Power.const (2*H)).mul hl).pow 2)).small (δ := d)
    (by unfold d; push_cast; linarith only [w₀.local_cost])
  have h₂ := ((((Power.const (10000000*128*G)).mul
    (((Power.base (-w₀.j)).pow 5).div (Power.base (-w₀.ℓ)))).mul hl).mul
      (Power.const P)).small (δ := d)
    (by unfold d; push_cast; linarith only [w₀.frozen])
  have h₃ := ((((Power.const (10000000*128*G)).mul (Power.nested (-w₀.j) (-ν₀))).mul hl).mul
    (Power.const P)).small (δ := d) (by unfold d; linarith only [w₀.angular])
  have h₄ := ((((Power.const 128).mul ((Power.const (128*16^3)).mul hu)).mul
    (Power.const G)).mul (Power.nested (-w₀.q) (-ν₀))).mul (Power.const P)
  have hs := h₄.small (δ := d) (by unfold d; linarith only [w₀.remote])
  have h₅ := (((((Power.const C).mul hl).mul (Power.const G)).mul
    ((Power.base (-w₀.j)).div (Power.base (-w₀.q)))).mul (Power.const P)).small (δ := d)
    (by unfold d; linarith only [w₀.shift])
  have h₆ := (((Power.const (c₀/8^3*G*blurCharge)).mul (Power.nested (-w₀.k) (-3-ν₀))).mul
    ((Power.const 2).mul hl)).small (δ := d) (by unfold d; linarith only [w₀.returns])
  unfold Indices.cost
  simpa only [d,Indices.cost,errorSum,fee,variationCost,localSize,remoteSize,mul_add,add_mul]
    using h₁.add ((((h₂.add h₃).add hs).add h₅).add h₆)

theorem Indices.error_le (N H C G c₀ P : ℝ) (hd : 0 < d) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), w₀.cost N H C G c₀ P ρ ≤
      d/2*(ρ^(-w₀.k))^(-ν₀)*ρ^w₀.m := by
  filter_upwards [w₀.small_costs N H C G c₀ P _ (half_pos hd),
    self_mem_nhdsWithin] with ρ hr hr'
  have hp := mem_Ioi.mp hr'
  rwa [← Real.rpow_mul hp.le,neg_mul_neg,mul_assoc,← Real.rpow_add hp]

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
