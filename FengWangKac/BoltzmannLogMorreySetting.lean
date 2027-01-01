import FengWangKac.BoltzmannLogMorreySupply
import FengWangKac.BoltzmannLogMorreyClosed

/-! # Ordering the choices for a uniform critical-data theorem -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}

structure Setting (b : Angular) (γ κ τ I B N M R a δ ε ε₀ : ℝ)
    (w : Velocity) (n n₁ n₂ : ℕ) : Prop where
  initial : 1 ≤ I
  margin : I+1 ≤ B
  temperature : 0 < τ
  size : a ∈ Ioc (0:ℝ) (1/5)
  available : a ≤ R
  tolerance : 0 < δ
  outer : δ ≤ a^(3:ℝ)
  mechanism : ∃ c₀ : ℝ, (∀ ⦃g : Velocity → ℝ⦄, Density g →
    velocityL1 g (thermal τ w) ≤ δ → Reservoir g c₀) ∧
    Refines b γ κ τ I B c₀ ε n ∧ ∃ ε₁ : ℝ,
      Carries b γ κ B c₀ ε ε₀ ε₁ n n₁ ∧ Supplies b γ κ τ B N M a ε₁ w n₁ n₂

theorem setting (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hI : 1 ≤ I) (hτ : 0 < τ) (w : Velocity) :
    ∃ n n₁ n₂ : ℕ, ∃ B ε : ℝ, ∃ ε₀ > (0:ℝ), ∀ N : ℝ, ∃ M : ℝ,
      ∀ ⦃R : ℝ⦄, 0 < R → ∃ a : ℝ, ∃ δ > (0:ℝ),
        Setting b γ κ τ I B N M R a δ ε ε₀ w n n₁ n₂ := by
  obtain ⟨c₀,hc,d,hd,hh⟩ := thermal_reserve hτ w
  obtain ⟨B,hB,n,ε,hε,href⟩ := refinement hγ hb he hk hI hτ hc
  have h₁ : 1 ≤ B := by linarith
  obtain ⟨n₁,ε₀,hε₀,ε₁,hε₁,hcarry⟩ := choose hγ hb he hk h₁ hc hε n
  have hu : κ < 3 := by linarith only [hγ.1,hb.exponent.1,he]
  obtain ⟨n₂,hs⟩ := supply hγ hb.folded ⟨hk,hu⟩ h₁ hε₁ n₁
  refine ⟨n,n₁,n₂,B,ε,ε₀,hε₀,?_⟩
  intro N
  obtain ⟨M,hm⟩ := hs hτ N
  refine ⟨M,?_⟩
  intro R hR
  obtain ⟨a,ha,hR',hsp⟩ := hm hR
  have hδ := lt_min hd (Real.rpow_pos_of_pos ha.1 (3:ℝ))
  exact ⟨a,_,hδ,hI,hB,hτ,ha,hR',hδ,min_le_right _ _,c₀,
    fun {_} hf hv => hh hf (hv.trans (min_le_left _ _)),href,ε₁,hcarry,hsp w⟩

theorem Setting.gain (h : Setting b γ κ τ I B N M R a δ ε ε₀ w n n₁ n₂)
    (hl : S.Limit φ u) (hT : 0 < T) (hi : AllCuts f κ I)
    (hs : ∀ t ∈ Icc (0:ℝ) T, StateAt (u t) (thermal τ w) κ a B δ ε n) :
    AllCuts (u T) κ (B-1) ∧ ∃ j > κ, ∃ X, CapMass.Growth (u T) 0 X j := by
  obtain ⟨_,hf,href,_⟩ := h.mechanism
  exact href (w := w) hl hT ⟨h.size.1,h.size.2.trans (by norm_num)⟩ hi
    (fun t ht => (hs t ht).pressure)
    (fun t ht => hf (hl.density _ ht.1) (hs t ht).near)
    (fun t ht => (hs t ht).near.trans h.outer) (fun t ht => (hs t ht).caps)

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
