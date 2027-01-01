import FengWangKac.BoltzmannSpatialDiscount
import FengWangKac.BoltzmannSpatialDamping

/-! # Improved weak drift for differences of translated cones -/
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
open Comparison

def chargeCost (b : Angular) (γ M δ q R r : ℝ) :=
  discounted γ M δ q R r * fractional b q

theorem freeze_gap (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1) (hν : ν₀ < q)
    (hg : g =ᵐ[volume] f) (hi : Integrable (Viscosity.difference g) (full b γ).law)
    (x : Velocity) :
    |sample (LocalMass.gap r h) (flux b γ g) x -
      ∫ z, motion γ (LocalMass.gap r h) f x z.1 z.2 ∂angular b| ≤
        chargeCost b γ M δ q R r := by
  have hp := probe_gap hr.1 hh
  have hc := hν.trans_le hq.2
  have h₁ := action_int hf hp hb hc hγ x
  have h₂ := frozen_int hf hp (firstMoment hb hc) hγ x
  rw [test hf hp hb hc hγ hg hi,← (main_term hf hp (firstMoment hb hc) hγ x).2]
  have he : Integrable (fun z => correction γ (LocalMass.gap r h) f x z.1 z.2)
      (frames b) := h₁.sub h₂
  refine (congrArg (abs : ℝ → ℝ) (integral_sub h₁ h₂).symm).trans_le ?_
  refine (congrArg (abs : ℝ → ℝ) (integral_prod _ he)).trans_le ?_
  have ht : Expected (angleMeasure b) (fun s => s^q) (fractional b q) :=
    ⟨hb.moment hν,le_rfl⟩
  have hu := ht.scale (discounted_nn hr.1 hR.1 hf.pos γ δ q)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae he.integral_prod_left.abs hu.integrable ?_).trans hu.le)
  filter_upwards [angleMeasure_range hb.folded] with s hs
  exact discounted_bound hf hr hh hγ hs hR hq x

theorem fractional_drift (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 1)
    (hX : 1+‖x‖ ≤ X) (hK : 1 ≤ K) (hh : ‖h‖ ≤ r)
    (hc : 0 < c) (hl : ∀ w, ‖w‖ ≤ 10 → c ≤ f w) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hu : ν₀ < 1)
    (ha : 2*(K*r) ≤ π/2)
    (hx : ∀ y, sample (LocalMass.gap r h) f y ≤ sample (LocalMass.gap r h) f x)
    (h₀ : 0 ≤ sample (LocalMass.gap r h) f x)
    (hz : spread M δ X K r ≤ core/2 * sample (LocalMass.gap r h) f x)
    (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1) (hν : ν₀ < q)
    (hg : g =ᵐ[volume] f) (hi : Integrable (Viscosity.difference g) (full b γ).law) :
    sample (LocalMass.gap r h) (flux b γ g) x +
      damping c l ν₀ X K r * sample (LocalMass.gap r h) f x ≤ chargeCost b γ M δ q R r := by
  have hm := damped hf hr.1 hX hK hh hc hl hγ hb hu ha hx h₀ hz
  have he := (abs_le.mp (freeze_gap hf hr hh hb hγ hR hq hν hg hi x)).2
  linarith only [hm,he]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
