import FengWangKac.BoltzmannFixedBallSpeed

/-! # Integrating the localized speed against the actual pressure at the prescribed center -/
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

theorem travel (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hr : 0 < r) (hs : 0 ≤ s) (ht : s ≤ t)
    (hK : 1 ≤ K) (hm : ∀ z ∈ Icc s t, Adaptive.Growth (u z) κ (1024*K) r)
    (hC : Slope 3 C) (hH : Tilt 3 H) (y : Velocity) :
    r^ν₀*(evolution 3 (512*r) r y u t - evolution 3 (512*r) r y u s) ≤
      charge γ G H C ν₀ * K * r^κ * ∫ z in Ioc s t, K+pressure (u z) r κ y := by
  have ha : 0 < 512*r := by positivity
  have hsub : Icc s t ⊆ Ici (0:ℝ) := fun _ h => hs.trans h.1
  have hv := (evolution_lip hl ha hr (by norm_num : 1 ≤ 3) y).mono hsub
  obtain ⟨hi,hh⟩ := integral_derivative_ae ht hv (lip_deriv hv)
  rw [intervalIntegral.integral_of_le ht] at hh
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hi
  have hp : IntegrableOn (fun z => K+pressure (u z) r κ y) (Icc s t) := ((continuousOn_const (c:=K)).add
    ((pressure_lip hl hk hr y).continuousOn.mono hsub)).integrableOn_Icc
  rw [← hh,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (h₁.const_mul _) ((hp.mono_set Ioc_subset_Icc_self).const_mul _) ?_
  have hsub' : Ioc s t ⊆ Ioi (0:ℝ) := fun _ h => hs.trans_lt h.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono
    (Measure.restrict_mono hsub' le_rfl)
    (evolution_ae hl hb hν ha hr (by norm_num : 1 ≤ 3) y)] with z hz hd
  obtain ⟨x,hx,hx'⟩ := hd
  rw [hx']
  exact speed_limit hg hb.exponent.1 S.soft hk hu he hr hK (hm z (Ioc_subset_Icc_self hz))
    hx hC hH (CapMass.test_int hl hb hν (hs.trans hz.1.le) hr x)

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
