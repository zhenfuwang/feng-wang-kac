import FengWangKac.BoltzmannMassCrossingBackground
import FengWangKac.BoltzmannMassCrossingPlan

/-! # Critical mass propagation while a quadratic bound holds -/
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
namespace MassCrossing
open KineticBand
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
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}
variable {a₄ V₂ U₄ s₂ R₁ Y₃ N₅ κ₄ : ℝ} {n₆ n₇ : ℕ}
open Appendix.Regularized

structure Setup (b : Angular) (γ₀ γ ν₀ κ U c₀ A₀ M a ε₀ V T₀ : ℝ) (n₁ : ℕ) : Prop where
  soft : VerySoft γ₀
  above : γ₀ ≤ γ
  angular : ν₀ < 1
  critical : κ ∈ Ico (2:ℝ) 3
  coefficient : 2 ≤ U
  amplitude : 0 < c₀
  exponent : 0 < A₀
  radius : a ∈ Ioc (0:ℝ) (1/5)
  mechanism : ∃ n : ℕ, ∃ ε ε₁ Y : ℝ, ε ≤ 1 ∧ 0 < ε₁ ∧ ε₀ ≤ ε₁/2 ∧ 1 ≤ Y ∧
    2^(n₁+1)*(2^(n₁+1)*M) ≤ Y*(ε₁*a^3) ∧
    SpatialStart.cost b (2*U) γ₀ a*T₀ ≤ min (a^3) (ε₁/2*a^3/Y^n₁) ∧
    Cascade b γ κ U (stock b U c₀ A₀) ε ε₀ ε₁ n n₁ ∧
    Decays b γ ν₀ κ (amount (stock b U c₀ A₀)) 12 (128*U) a ε V n

structure Input (f : Velocity → ℝ) (U c₀ A₀ a ε₀ κ : ℝ) (n₁ : ℕ) : Prop where
  floor : ∀ v, bell c₀ A₀ v ≤ f v
  large : CapMass.Growth f 0 (U-1) κ
  small : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁

def fixedBalls (b : Angular) (U c₀ A₀ : ℝ) (f : Velocity → ℝ) :=
  Reservoir f (stock b U c₀ A₀)

theorem fixed_supply (hc : 0 < c₀) (b : Angular) (U A₀ : ℝ) :
    Supplies (fixedBalls b U c₀ A₀) (amount (stock b U c₀ A₀)) 12 := by
  intro f g hg heq h
  exact SharpCooling.reserve hg (stock_pos hc _ _ _) (transfer_reserve heq h)

theorem Setup.asPlan (h : Setup b γ₀ γ ν₀ κ U c₀ A₀ M a ε₀ V T₀ n₁) :
    Plan (fixedBalls b U c₀ A₀) b γ₀ γ ν₀ κ U (amount (stock b U c₀ A₀)) 12 M a ε₀ V T₀ n₁ :=
  ⟨h.soft,h.above,h.angular,h.critical,h.coefficient,fixed_supply h.amplitude _ _ _,h.radius,
    h.mechanism⟩

theorem Setup.control_from (h : Setup b γ₀ γ ν₀ κ U c₀ A₀ M a ε₀ V T₀ n₁)
    (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a₁ A L)
    (he : q₁ 0 = f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hlarge : CapMass.Growth f 0 (U-1) κ)
    (hsmall₀ : ∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁)
    (hres : ∀ s ∈ Icc (0:ℝ) T, Reservoir (u s) (stock b U c₀ A₀)) (ht' : T ≤ T₀)
    (hg : ∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 (2*U) 2)
    (hm : ∀ s ∈ Icc (0:ℝ) T, Expected volume (Relaxation.weight (n₁+1) (u s)) M) :
    (∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 U κ) ∧
    ∀ s ∈ Ioc (0:ℝ) T, ∀ v, q₁ s v ≤ SharpCooling.upper ν₀ κ V s := by
  exact h.asPlan.control_from hl hu he hb hlarge hsmall₀ hres ht' hg hm

theorem Setup.control (h : Setup b γ₀ γ ν₀ κ U c₀ A₀ M a ε₀ V T₀ n₁)
    (hl : S.Limit φ u) (hu : LogSolution b γ q₁ T c C a₁ A L)
    (he : q₁ 0 = f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hi : Input f U c₀ A₀ a ε₀ κ n₁) (ht : T ≤ 1) (ht' : T ≤ T₀)
    (hg : ∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 (2*U) 2)
    (hm : ∀ s ∈ Icc (0:ℝ) T, Expected volume (Relaxation.weight (n₁+1) (u s)) M) :
    (∀ s ∈ Icc (0:ℝ) T, CapMass.Growth (u s) 0 U κ) ∧
    ∀ s ∈ Ioc (0:ℝ) T, ∀ v, q₁ s v ≤ SharpCooling.upper ν₀ κ V s := by
  have hU : 1 ≤ U := by linarith only [h.coefficient]
  have hf := lower hl hu he hU hb h.amplitude h.exponent hi.floor ht hg
  refine h.control_from hl hu he hb hi.large hi.small ?_ ht' hg hm
  intro s hs
  refine portion ?_ h.amplitude h.exponent
  filter_upwards [hl.agreement hu he hs] with v hv
  exact (hf s hs v).trans_eq hv.symm

end MassCrossing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
