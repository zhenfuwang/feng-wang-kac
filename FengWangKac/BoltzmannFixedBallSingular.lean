import FengWangKac.BoltzmannFixedBallPulse

/-! # An intrinsic time threshold for stationary excess, common to all singular times -/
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

theorem singular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    ∃ δ > (0:ℝ), ∀ T > (0:ℝ), ¬ Partial.LocallyBounded u T →
      ∀ s ∈ Ico (0:ℝ) T, ∀ a ∈ Ioc (0:ℝ) 1, ∀ᶠ K in atTop,
        Episode u s T (-γ-ν₀) ν₀ δ a K := by
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν
  obtain ⟨C,hC⟩ := slope_exists 3
  obtain ⟨H,hH⟩ := tilt 3
  obtain ⟨d,hd,hh⟩ := MassWindows.duration hl hb hc
  have hp := charge_pos S.soft hg.size H C ν₀
  let δ := min (d/2) (1/4/charge γ G H C ν₀)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h₀ : charge γ G H C ν₀ * δ ≤ 1/4 := (le_div_iff₀' hp).mp (min_le_right _ _)
  refine ⟨δ,hδ,fun T ht hn s hs a ha => ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hh T ht hn s hs a ha.1] with K hK hw
  exact locate hl hb hg hν (by linarith) (by linarith [S.soft.1,hb.exponent.1]) (by ring)
    hs.1 ha.2 hK hC hH hδ (min_le_left _ _) h₀ hw

theorem elapsed (hs : s ≤ t) (hr : r ∈ Ioc (0:ℝ) 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (hK : 1 ≤ K) (hm : ∀ z ∈ Icc s t, Adaptive.Growth (u z) κ (1024*K) r)
    (hl : S.Limit φ u) (hs₀ : 0 ≤ s) (y : Velocity) :
    (∫ z in Ioc s t, K+pressure (u z) r κ y) ≤ 131073*K*width r*(t-s) := by
  have hi : IntegrableOn (fun z => K+pressure (u z) r κ y) (Ioc s t) :=
    (((continuousOn_const (c:=K)).add ((pressure_lip hl hk hr.1 y).continuousOn.mono
      (show Icc s t ⊆ Ici 0 from fun _ hz => hs₀.trans hz.1))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  have hv : ∀ᵐ z ∂volume.restrict (Ioc s t), K+pressure (u z) r κ y ≤ 131073*K*width r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    linarith only [logarithm hk hu y r hr (hm z (Ioc_subset_Icc_self hz)),
      le_mul_of_one_le_right (by linarith : 0 ≤ K) (width_one r)]
  refine (integral_mono_ae hi (integrableOn_const measure_Ioc_lt_top.ne) hv).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hs,smul_eq_mul,mul_comm]

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
