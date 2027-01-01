import FengWangKac.BoltzmannSpatialLocation
import FengWangKac.BoltzmannSpatialFraction

/-! # Sufficient scale inequalities for decay above a barrier -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}

def Slice (g : Velocity → ℝ) (c M δ : ℝ) : Prop :=
  ∃ f, g =ᵐ[volume] f ∧ Profile f M δ ∧ ∀ w, ‖w‖ ≤ 10 → c ≤ f w

def Slab (u : ℝ → Velocity → ℝ) (s t c M δ : ℝ) : Prop :=
  ∀ a ∈ Icc s t, Slice (u a) c M δ

structure Coupled (b : Angular) (γ l ν₀ c M δ q R X K r Y d : ℝ) : Prop where
  radius : 0 < r
  small : r ≤ 1
  high : 1 ≤ X
  band : 1 ≤ K
  angle : 2*(K*r) ≤ π/2
  cutoff : R ∈ Ioc (0:ℝ) 1
  exponent : q ∈ Icc δ 1
  order : ν₀ < q
  level : 0 < Y
  positive : 0 < d
  spread_le : spread M δ X K r ≤ core/2*Y
  error_le : chargeCost b γ M δ q R r ≤ d*Y
  loss : 2*d ≤ damping c l ν₀ X K r

theorem same_sample (he : g =ᵐ[volume] f) (ψ : Velocity → ℝ) (x : Velocity) :
    sample ψ g x = sample ψ f x :=
  integral_congr_ae (he.mono fun z hz => congrArg (ψ (z-x) * ·) hz)

theorem Coupled.drift (hs : Coupled b γ l ν₀ c M δ q R X K r Y d)
    (hg : Slice g c M δ) (hc : 0 < c) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hh : ‖h‖ ≤ r)
    (hi : Integrable (Viscosity.difference g) (full b γ).law)
    (he : Exterior g r X (Y/2)) (hx : Top X (LocalMass.gap r h) g x)
    (ht : Y ≤ tapered X (LocalMass.gap r h) g x) :
    variation b γ X (LocalMass.gap r h) g x + d * tapered X (LocalMass.gap r h) g x ≤ 0 := by
  have hp := probe_gap hs.radius hh
  have hy := hs.level
  obtain ⟨hX,ho,hm⟩ := localized_top hp he (half_pos hy).le hx
    ((half_lt_self hy).trans_le ht)
  obtain ⟨f,ha,hf,hl⟩ := hg
  have hz (y : Velocity) := same_sample ha (LocalMass.gap r h) y
  simp_rw [hz] at hm
  rw [tapered,ho,one_mul,hz] at ht
  have hr := hs.spread_le.trans (mul_le_mul_of_nonneg_left ht (half_pos core_pos).le)
  have h₀ := hy.le.trans ht
  have hw := fractional_drift hf ⟨hs.radius,hs.small⟩ hX hs.band hh hc hl hγ hb
    (hs.order.trans_le hs.exponent.2) hs.angle hm h₀ hr hs.cutoff hs.exponent hs.order ha hi
  have hv := hs.error_le.trans (mul_le_mul_of_nonneg_left ht hs.positive.le)
  have hu := mul_le_mul_of_nonneg_right hs.loss h₀
  rw [variation,tapered,ho,one_mul,one_mul,hz]
  unfold sample at hw hu hv ⊢
  linarith only [hw,hv,hu]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
