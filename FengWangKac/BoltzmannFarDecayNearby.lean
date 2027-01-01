import FengWangKac.BoltzmannFarDecayInterval
import FengWangKac.BoltzmannCriticalStabilityStability

/-! # Time-uniform L1 control under weighted critical mass smallness alone and a velocity moment -/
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
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}

def Nearby (b : Angular) (γ ν₀ κ U N M R ε₀ V ε δ : ℝ)
    (n₁ n₂ : ℕ) (q₀ : ℝ → Velocity → ℝ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u q₁ : ℝ → Velocity → ℝ⦄
    ⦃T c C a A L : ℝ⦄, S.Limit φ u →
    LogSolution b γ q₁ T c C a A L → q₁ 0 = f → (∀ r ∈ Ioc (0:ℝ) R, Light f r κ ε₀ n₁) → Relaxation.moment (2*(n₂+6)) f ≤ N →
    velocityL1 f (q₀ 0) ≤ δ →
    UniformBounds q₁ T ν₀ κ U M V n₂ ∧ ∀ t ∈ Icc 0 T, velocityL1 (q₁ t) (q₀ t) ≤ ε

theorem Regime.stability (h : Regime b γ ν₀ κ U c₀ N M R a ε₀ V n₁ n₂)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D) (hk : κ ∈ Ico (2:ℝ) 3)
    (hq : LongTime.Regular b γ q₀) (htr : Tracks q₀ U c₀)
    (heq : Tendsto (fun t => velocityL1 (q₀ t) (equilibriumDensity (q₀ 0))) atTop (𝓝 0))
    (hε : 0 < ε) :
    ∃ δ > (0:ℝ), Nearby b γ ν₀ κ U N M R ε₀ V ε δ n₁ n₂ q₀ := by
  obtain ⟨d,hd,hnear⟩ := htr h.size.1
  obtain ⟨s,hs,η,hη,hend⟩ := horizon hq heq hb ((SharpCooling.upper ν₀ κ V 1)^2) M
    (lt_min hε hd)
  obtain ⟨δ,hδ,ht⟩ := BalanceTail.Neighborhood.track hq hb hγ hγ
    (zero_lt_one.trans_le hs) (lt_min hη hd)
  refine ⟨δ,hδ,?_⟩
  intro f S φ u q₁ T c C a' A L hl hu hi hL hm hv
  have ht' := ht.self_of_nhdsWithin (show γ ∈ Ioc (-3:ℝ) (-2) from hγ)
    hγ le_rfl hu (by rwa [hi])
  have hh (t) (ht : t ∈ Icc (0:ℝ) T) (hn : velocityL1 (q₁ t) (q₀ t) ≤ d) :
      Background (u t) a U c₀ := by
    refine hnear ht.1 (hl.density _ ht.1) (le_trans (le_of_eq ?_) hn)
    apply integral_congr_ae
    filter_upwards [hl.agreement hu hi ht] with v hv'
    rw [hv']
  have hx : ∀ t ∈ Icc 0 T, velocityL1 (q₁ t) (q₀ t) ≤ min ε d := by
    refine hend hγ hu (fun t h => (ht' t h).trans (min_le_left _ _)) ?_
    intro hT
    refine h.entry hl hk hb.exponent.1 (restrict_solution hu hT) hi hL hm ?_ hs
    intro t ht
    have ht₁ := ht.2.trans hT.2
    exact hh t ⟨ht.1,ht₁⟩ ((ht' t ⟨ht.1,le_min ht₁ ht.2⟩).trans (min_le_right _ _))
  exact ⟨h.bootstrap hl hk hu hi hL hm
    (fun t ht => hh t ht ((hx t ht).trans (min_le_right _ _))),
    fun t ht => (hx t ht).trans (min_le_left _ _)⟩

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
