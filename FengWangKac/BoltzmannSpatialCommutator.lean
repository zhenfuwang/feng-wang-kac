import FengWangKac.BoltzmannSpatialWeak

/-! # Quantitative freezing at any center and any angular order below one -/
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

/-- The weak collision term differs from a translation generator frozen at the
test center by an explicit short-distance and long-distance error. The profile
may be changed on a null set before computing the weak derivative. -/
theorem freeze (hf : Profile f M δ) (hp : Probe r ψ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1) (hν : ν₀ < q)
    (hg : g =ᵐ[volume] f) (hi : Integrable (Viscosity.difference g) (full b γ).law)
    (x : Velocity) :
    |sample ψ (flux b γ g) x - ∫ z, motion γ ψ f x z.1 z.2 ∂angular b| ≤
      cost b γ M δ q R r := by
  have hc := hν.trans_le hq.2
  have h₁ := action_int hf hp hb hc hγ x
  have h₂ := frozen_int hf hp (firstMoment hb hc) hγ x
  rw [test hf hp hb hc hγ hg hi,← (main_term hf hp (firstMoment hb hc) hγ x).2]
  refine (congrArg (abs : ℝ → ℝ) (integral_sub h₁ h₂).symm).trans_le ?_
  exact abs_integral_le_integral_abs.trans (integrated hf hp hb hγ hR hq hν x).le

theorem contact (hf : Profile f M δ) (hp : Probe r ψ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1) (hν : ν₀ < q)
    (hg : g =ᵐ[volume] f) (hi : Integrable (Viscosity.difference g) (full b γ).law)
    (hx : ∀ y, sample ψ f y ≤ sample ψ f x) :
    sample ψ (flux b γ g) x ≤ cost b γ M δ q R r := by
  have he := (abs_le.mp (freeze hf hp hb hγ hR hq hν hg hi x)).2
  have hm : (∫ z, motion γ ψ f x z.1 z.2 ∂angular b) ≤ 0 :=
    integral_nonpos fun _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity) (hf.nonneg _)) (sub_nonpos.mpr (hx _))
  linarith only [hm,he]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
