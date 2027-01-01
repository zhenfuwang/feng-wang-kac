import FengWangKac.BoltzmannSpatialSides
import FengWangKac.BoltzmannSpatialNear

/-! # A radial majorant for the short-range error -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}

def short (γ M δ q R r s : ℝ) (J : Spin) :=
  (6*M * r^(δ-q) * (s*R)^q * R^γ) * localPower γ (R⁻¹ • spoke J 0)

theorem short_nn (hM : 0 < M) (hr : 0 < r) (hs : FoldAngle s) (hR : 0 < R) :
    0 ≤ short γ M δ q R r s J := by
  have ht := hs.1
  exact mul_nonneg (by positivity) (localPower_nonneg _ _)

theorem radial_meas (γ : ℝ) : Measurable (localPower γ) :=
  ((measurable_id.pow_const _).indicator measurableSet_Iio).comp measurable_id.norm

theorem short_meas (γ M δ q R r s : ℝ) : Measurable (short γ M δ q R r s) :=
  measurable_const.mul ((radial_meas γ).comp
    (measurable_const.smul (Raw.volume_spoke 0).measurable))

theorem short_cost (hγ : VerySoft γ) (hM : 0 < M) (hr : 0 < r)
    (hs : FoldAngle s) (hR : 0 < R) :
    Expected (spinLaw 0) (short γ M δ q R r s)
      ((6*M*r^(δ-q)*(s*R)^q*R^γ) * (R^3 * Morrey.price γ)) := by
  have hi := Morrey.scaled_price hγ hR
  have ht := hs.1
  have hh : Expected (spinLaw 0) (fun J => localPower γ (R⁻¹ • spoke J 0))
      (R^3 * Morrey.price γ) :=
    ⟨(Raw.volume_spoke 0).integrable_comp_of_integrable hi.integrable,
      (integral_preserving (Raw.volume_spoke 0) hi.integrable.aestronglyMeasurable).trans_le hi.le⟩
  exact hh.scale (by positivity)

theorem short_error (hf : Profile f M δ) (hp : Probe r ψ) (hs : FoldAngle s)
    (hR : 0 < R) (hq : q ∈ Icc δ 1) (hJ : 0 < |J.1|) (hd : |J.1| < R)
    (x v : Velocity) (γ : ℝ) :
    error γ s ψ f x (J,v) ≤ short γ M δ q R r s J := by
  have hh := Morrey.local_loss (z := spoke J 0) hR (le_refl (1:ℝ))
    (by rwa [spoke_norm]) γ
  rw [spoke_norm,mul_one,one_mul] at hh
  have h := near hf hp hs hq hJ x v
  have ht := hs.1
  have hr := hp.radius
  have hm := hf.pos
  have hq' := hf.exponent.1.trans hq.1
  have he := h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_pos ht hJ).le (mul_le_mul_of_nonneg_left hd.le ht.le) hq') (by positivity))
  unfold error short
  dsimp only
  refine le_trans (le_of_eq ?_) ((mul_le_mul he hh (by positivity)
    (by positivity)).trans_eq (by ring))
  ring

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
