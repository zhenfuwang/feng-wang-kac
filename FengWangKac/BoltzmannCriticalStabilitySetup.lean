import FengWangKac.BoltzmannCriticalStabilityAgreement
import FengWangKac.BoltzmannCriticalStabilityImprovement
import FengWangKac.BoltzmannCriticalStabilityStarter

/-! # A common pressure threshold and smoothing estimate at the critical exponent -/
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
namespace CriticalStability
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}

open SharpCooling

def Background (f : Velocity → ℝ) (a U c₀ : ℝ) :=
  Reservoir f c₀ ∧ CapMass.Growth f a U 3

structure Setup (b : Angular) (γ ν₀ κ U c₀ I B N M R a ε₀ V : ℝ) (n₁ n₂ : ℕ) : Prop where
  initial : 1 ≤ I
  margin : I+1 ≤ B
  floor : 0 < c₀
  size : a ∈ Ioc (0:ℝ) (1/5)
  available : a ≤ R
  high : 1 ≤ V
  mechanism : ∃ n : ℕ, ∃ ε ε₁ : ℝ, Improves b γ κ U I B c₀ ε n ∧
    Carries b γ κ B c₀ ε ε₀ ε₁ n n₁ ∧ Starter b γ κ U B N M a ε₁ n₁ n₂ ∧
    Cools b γ ν₀ κ (amount c₀) 12 B a ε V n

theorem setup (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hI : 1 ≤ I) (hU : 1 ≤ U) (hc : 0 < c₀) :
    ∃ n₁ n₂ : ℕ, ∃ B ≥ (1:ℝ), ∃ ε₀ > (0:ℝ), ∀ N : ℝ, ∃ M : ℝ,
      ∀ ⦃R : ℝ⦄, 0 < R → ∃ a V : ℝ, Setup b γ ν₀ κ U c₀ I B N M R a ε₀ V n₁ n₂ := by
  obtain ⟨B,hB,n,ε,hε,href⟩ := improvement hγ hb he hk hI hU hc
  have h₁ : 1 ≤ B := by linarith
  have hu : κ < 3 := by linarith only [hγ.1,hb.exponent.1,he]
  obtain ⟨n₀,ε₂,hε₂,hcool⟩ := smoothing hγ hb (show γ + κ = -ν₀ by linarith only [he])
    ⟨by linarith,hu⟩ (amount_pos hc) (by norm_num : (0:ℝ) < 12) h₁
  obtain ⟨n₁,ε₀,hε₀,ε₁,hε₁,hcarry⟩ :=
    LogMorrey.choose hγ hb he hk h₁ hc (lt_min hε hε₂) (max n n₀)
  obtain ⟨n₂,hs⟩ := starter hγ hb.folded ⟨hk,hu⟩ h₁ hε₁ n₁
  refine ⟨n₁,n₂,B,h₁,ε₀,hε₀,?_⟩
  intro N
  obtain ⟨M,hm⟩ := hs hU N
  refine ⟨M,?_⟩
  intro R hR
  obtain ⟨a,ha,hR',hsp⟩ := hm hR
  obtain ⟨V,hV,hv⟩ := hcool ha.1
  refine ⟨a,V,hI,hB,hc,ha,hR',hV,_,_,_,?_,hcarry,hsp,
    hv (le_max_right _ _) (min_le_right _ _)⟩
  intro f S φ u T a' hl hT ha' hi hp hF hv' hL
  exact href hl hT ha' hi hp hF hv' fun t ht r hr =>
    lighter hr.1 (hl.density t ht.1) (le_max_left _ _) (min_le_left _ _) (hL t ht r hr)

end CriticalStability
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
