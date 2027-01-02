import FengWangKac.BoltzmannFixedBallStay
import FengWangKac.BoltzmannFixedBallClock
import FengWangKac.BoltzmannFixedBallLog

/-! # A single stationary concentration interval with controlled coarser scales -/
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

def Episode (u : ℝ → Velocity → ℝ) (s T κ ν δ a K : ℝ) :=
  ∃ r ∈ Ioc (0:ℝ) a, ∃ y : Velocity, ∃ s₀ t : ℝ, s ≤ s₀ ∧ s₀ < t ∧ t ≤ T ∧
    (∫ z in Ioc s₀ t, K+pressure (u z) r κ y) = δ*r^ν ∧
    (∀ z ∈ Icc s₀ t, Adaptive.Growth (u z) κ (1024*K) r) ∧
    ∀ z ∈ Icc s₀ t, K*r^κ/4 < ∫ v in closedBall y (reach*r), u z v

theorem locate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hs : 0 ≤ s) (ha : a ≤ 1)
    (hK : 1 ≤ K) (hC : Slope 3 C) (hH : Tilt 3 H)
    (hδ : 0 < δ) (hd : δ ≤ d/2) (hh : charge γ G H C ν₀ * δ ≤ 1/4)
    (h : Pulse u s T κ ν₀ d a K) : Episode u s T κ ν₀ δ a K := by
  obtain ⟨r,hr,t,ht,hs₀,hw,hp⟩ := h
  have hr₀ := hr.1
  have hK' := one_pos.trans_le hK
  have hd₀ : 0 < d := by linarith
  let s₀ := t-d*r^ν₀/K
  let t₀ := (s₀+t)/2
  have hs₁ : s₀ < t := sub_lt_self _ (by positivity)
  have ht₀ : t₀ ∈ Ioo s₀ t := ⟨by unfold t₀;linarith,by unfold t₀;linarith⟩
  have hz₀ := hs.trans hs₀
  have hm : ∀ z ∈ Icc s₀ t, Adaptive.Growth (u z) κ (1024*K) r := fun z hz =>
    coarse (hl.density _ (hz₀.trans hz.1)) hr₀ hu hK (hw z hz)
  obtain ⟨y,hy⟩ := CapMass.exists_peak hl (hz₀.trans ht₀.1.le) hr₀ (hr.2.trans ha)
  have hi : IntegrableOn (fun z => K+pressure (u z) r κ y) (Ioc s₀ t₀) :=
    (((continuousOn_const (c:=K)).add ((pressure_lip hl hk hr₀ y).continuousOn.mono
      (show Icc s₀ t₀ ⊆ Ici 0 from fun _ hz => hz₀.trans hz.1))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  have htime : δ*r^ν₀ ≤ K*(t₀-s₀) := by
    refine (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hr₀.le _)).trans_eq ?_
    unfold t₀ s₀
    field_simp
    ring
  obtain ⟨z,hz,h₁,h₂⟩ := FixedBall.window ht₀.1.le hi (fun a ha' =>
    le_add_of_nonneg_right (pressure_nn (hl.density _ (hz₀.trans ha'.1.le)) _ _ _))
    hK'.le (by positivity) htime
  have h₃ := hp t₀ ht₀
  rw [CapMass.path,hy.eq] at h₃
  refine ⟨r,hr,y,z,t₀,hs₀.trans hz.1,hz.2,ht₀.2.le.trans ht,h₁,
    fun _ hw' => hm _ (Icc_subset_Icc hz.1 ht₀.2.le hw'),?_⟩
  intro w hw'
  have hw₀ := hz.1.trans hw'.1
  exact stay hl hb hg hν hk hu he hr₀ (hz₀.trans hw₀) hw'.2 hK
    (fun _ hw'' => hm _ (Icc_subset_Icc hw₀ ht₀.2.le hw'')) hC hH h₃ hh (h₂ w hw')

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
