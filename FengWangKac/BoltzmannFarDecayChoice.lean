import FengWangKac.BoltzmannFarDecayCutoff

/-! # A uniform choice of scales at every velocity -/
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

theorem Tuning.locate (w₀ : Tuning κ ν₀) (B : ℝ) :
    ∀ᶠ Y in atTop, (1/(Y^w₀.b)^2)^w₀.n * remoteSize B (Y^w₀.b) κ < Y^(-w₀.s) := by
  have h := lower_power ((((Power.const 1).div ((Power.base w₀.b).pow 2)).pow w₀.n).mul
    ((Power.const B).mul (Power.nested w₀.b κ))) (δ := -w₀.s)
    (by push_cast; linarith only [w₀.width]) (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with Y ht hy
  exact ht.trans_lt (mul_lt_of_lt_one_left (by positivity) (by norm_num))

theorem Tuning.choice (w₀ : Tuning κ ν₀) (N H C G B : ℝ) (hc : 0 < c₀)
    (hl : 0 < l) (hν : 0 < ν₀) (ha : 6*α = ν₀) :
    ∀ᶠ Y in atTop, ∀ ⦃r a : ℝ⦄, 0 < r → a ≤ 1 → Y^(6*w₀.p)*r ≤ a →
      ∃ R K J L Q Z₁ : ℝ, R*r ≤ a ∧
        Gear w₀.n κ ν₀ α N H C G c₀ B Y (rate c₀ l ν₀ Y) (Y^(-w₀.s)) R K J L Q Z₁ r := by
  filter_upwards [w₀.absorb N H C G B hc hl ha,w₀.reserve hν B,w₀.locate B,
    eventually_ge_atTop (64:ℝ)] with Y he hU ht hy
  intro r a hr ha' hh
  obtain ⟨hrr,Z₁,hz,hz',hq⟩ := Tuning.cutoff hy hr ha' hh
  obtain ⟨hg,hR,hJ,hL⟩ := Tuning.geometry hy hz
  exact ⟨_,_,_,_,_,_,hrr,hg,hR,by positivity,he,ht,hq,hU hz,hz',hJ,hL,rfl⟩

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
