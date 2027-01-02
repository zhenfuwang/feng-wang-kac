import FengWangKac.BoltzmannDiffusePatch

/-! # Renormalized angular constants for an occupied patch -/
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
namespace Diffuse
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
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}

def fraction (δ l : ℝ) := min l (2*δ*l/(π*4/3*(1/2:ℝ)^3))

theorem fraction_pos (hδ : 0 < δ) (hl : 0 < l) : 0 < fraction δ l :=
  lt_min hl (by positivity)

theorem reduced (hb : PowerAngles b β ν₀ (π/2) l D) (hδ : 0 < δ) :
    PowerAngles b β ν₀ (π/2) (fraction δ l) D :=
  ⟨hb.folded,hb.measurable,hb.exponent,hb.angle,fraction_pos hδ hb.lower_pos,hb.upper_pos,
    hb.marginal,fun _ hs => (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg hs.1.le _)).trans (hb.lower _ hs),hb.upper⟩

theorem fraction_bound (δ l ν₀ : ℝ) :
    negative (fraction δ l) ν₀ / 2 ≤ δ * bandFloor l ν₀ := by
  have h : (π*4/3*(1/2:ℝ)^3) * fraction δ l ≤ 2*δ*l :=
    (le_div_iff₀' (by positivity : (0:ℝ) < π*4/3*(1/2:ℝ)^3)).mp (min_le_right _ _)
  unfold negative bandFloor
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^(-1-ν₀))]

def cost (G M ν₀ : ℝ) := G*M^(3+ν₀)

theorem increased (hg : Charges b ν₀ G) (hν : 0 < ν₀) (hM : 1 ≤ M) :
    Charges b ν₀ (cost G M ν₀) := by
  have he : G ≤ cost G M ν₀ :=
    le_mul_of_one_le_right (zero_le_one.trans hg.size) (one_le_rpow hM (by positivity))
  exact ⟨hg.folded,hg.size.trans he,fun e => (hg.linear e).trans he,fun e R hr =>
    (hg.minimum e R hr).trans (mul_le_mul_of_nonneg_right he (by positivity)),
    fun e => (hg.cubic e).mono fun _ h => h.trans he⟩

theorem rescale (hM : 1 ≤ M) (hk : M ≤ K) (c₀ G₀ ν₀ E : ℝ) :
    c₀/8^3*G₀*blurCharge * (K/M)^(-3-ν₀) * (2*E) =
      c₀/8^3*cost G₀ M ν₀*blurCharge * K^(-3-ν₀) * (2*E) := by
  have hp := zero_lt_one.trans_le hM
  have hK := hp.trans_le hk
  rw [Real.div_rpow hK.le hp.le,show (-3-ν₀) = -(3+ν₀) by ring,Real.rpow_neg hp.le,
    div_inv_eq_mul,cost]
  ring

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
