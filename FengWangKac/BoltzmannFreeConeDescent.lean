import FengWangKac.BoltzmannFreeConeCoarse
import FengWangKac.BoltzmannHSEavScale

/-! # Descending through radii under a sustained-exceedance test -/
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
namespace FreeCone
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}

theorem descent (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hu : ν₀ < 1) (he : κ = -(γ+ν₀)) (hk : 0 < κ)
    (ha : 6*(α+α) = ν₀) (hH : 0 < H) (hη : η ∈ Ioc (0:ℝ) 1)
    (h₀ : H₀ ≤ H) (h₁ : H₀ ≤ H/2*2^ν₀)
    (hd : 0 < d) (hd' : H/2+d ≤ H₀) (hc : d*speed γ G κ α ≤ η/2)
    (ha₀ : 0 < a) (hX : 0 < X) (hx : X*a^(κ+α) = 1)
    (h : ∀ r ∈ Ioc (0:ℝ) a, 16^6*r ≤ 1 ∧ H*r^ν₀ ≤ T ∧ Quiet u T H ν₀ κ r (η*d/4)) :
    ∀ r ∈ Ioc (0:ℝ) a, ∀ t ∈ Icc (T-H/2*r^ν₀) T,
      CapMass.path u r t ≤ η*wall X α r*r^κ := by
  have hn := hb.exponent.1
  have hα : 0 < α := by linarith only [hn,ha]
  have hC := speed_pos S.soft (zero_lt_one.trans_le hg.size) hα κ
  refine LogMorrey.descend a ?_
  intro r hr ih t ht
  obtain ⟨hs,hT,hq⟩ := h r hr
  have hr' := hr.1
  have hW := wall_ge hX hr' α
  apply pulse hl hr' (by linarith) hη.1 hd hW hC hc hT h₀ hd' ht hq
  intro s hs'
  have hp := (sub_nonneg.mpr hT).trans ((sub_le_sub_left
    (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ r^ν₀)) _).trans hs'.1)
  refine change hl hb hg hu hr' he hk ha hs hW hp hs'.2 ?_
  intro z hz
  exact coarse hl hn hk hα hη.2 hH h₁ ha₀ hX hx hr' (hs'.1.trans hz.1)
    (hz.2.trans ht.2) (hp.trans hz.1) ih

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
