import FengWangKac.BoltzmannFixedBallMovingGlobal
import FengWangKac.BoltzmannCappedLossAlternative

/-! # A first-loss alternative from the initial datum in the entire strict supercritical range -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

open Appendix.ClassicalUpgrade Partial.Smoothing Terminal

/-- Either the classical conclusions hold, or at the first loss of regularity
    all the endpoint tests fail and every large level gives a stationary
    concentration interval. The same particle family is chaotic up to and
    including the first loss. No growth assumption is imposed on the limit. -/
theorem from_datum (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ < -2) :
    let Z := particles hf.slice hb.folded hγ
    ∃ u, FisherSolution b γ f u ∧ Relaxes u (equilibriumDensity f) ∧
      (∀ n, 2 ≤ n → WeakMaster b γ f C a (fun t => Z n t)) ∧
      ((∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q Z ∧
          ∀ t ≥ 0, u t =ᵐ[volume] q t) ∨
        ∃ T, FiniteLife b γ f T ∧ ClosedChaos Z u T ∧
          ¬ MassTest u T (-γ-ν₀) ∧ ¬ Endpoint u T (-γ-ν₀) ν₀ ∧
          (∃ d > (0:ℝ), ∀ s ∈ Ico (0:ℝ) T, ∀ a > (0:ℝ),
            ∀ᶠ K in atTop, Pulse u s T (-γ-ν₀) ν₀ d a K) ∧
          (∃ δ > (0:ℝ), ∀ s ∈ Ico (0:ℝ) T, ∀ a ∈ Ioc (0:ℝ) 1,
            ∀ᶠ K in atTop, Episode u s T (-γ-ν₀) ν₀ δ a K)) := by
  intro Z
  obtain ⟨P⟩ := scheme_exists hf hb hγ hg hd hc.le
  obtain ⟨φ,u,hP⟩ := P.limit_exists
  have hv := version_limit hP
  refine ⟨_,hv.fisher_solution,hv.relaxes hb,?_,?_⟩
  · intro n hn
    simp only [Z,particles,dif_pos hn]
    exact hf.slice.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos
  rcases Terminal.lifespan hf hb hγ with he|⟨T,he⟩
  · left
    apply hv.global_of_ceilings hf hb hg hd
    intro T hT
    obtain ⟨q,_,K,_,_,_,hi,hq⟩ := he T hT
    refine ⟨K,?_⟩
    unfold Ceiling
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [hv.agreement hq hi ht] with v hv'
    exact hv'.trans_le ((hq.slice _ ht).bounds.upper_const _)
  have hn := (CappedLoss.singular_at_lifespan hv hf hb hg hd hc.le he).2
  obtain ⟨d,hd',hw⟩ := MassWindows.duration hv hb hc
  obtain ⟨δ,hδ,hv'⟩ := FixedBall.singular hv hb hc
  exact Or.inr ⟨T,he,through_first_loss hP hf.slice hb hγ he,
    fun h => hn ((Landing.criterion hv hb hc he.1).mp h),
    fun h => hn ((endpoint_iff hv hb hc he.1).mp h),
    ⟨d,hd',hw T he.1 hn⟩,⟨δ,hδ,hv' T he.1 hn⟩⟩

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
