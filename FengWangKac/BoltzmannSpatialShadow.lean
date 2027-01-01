import FengWangKac.BoltzmannSpatialSpot
import FengWangKac.BoltzmannSpatialCircular

/-! # A velocity density for the kick averaged over a positive background -/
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

theorem multiply {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {G H : Y → ℝ}
    (hi : Integrable G μ) (hm : AEStronglyMeasurable H μ)
    (hb : ∃ c : ℝ, ∀ y, ‖H y‖ ≤ c) : Integrable (fun y => G y * H y) μ := by
  simpa only [mul_comm] using hi.bdd_mul hm hb

theorem spot_spin (x : Velocity) : Integrable (fun J => spot x (spoke J 0)) (spinLaw 0) :=
  (Raw.volume_spoke 0).integrable_comp_of_integrable (spot_int x)

theorem spot_total (x : Velocity) : (∫ J, spot x (spoke J 0) ∂spinLaw 0) = core :=
  (integral_preserving (Raw.volume_spoke 0) (spot_int x).aestronglyMeasurable).trans (spot_mass x)

theorem disintegrate (x : Velocity) (t : ℝ) (hc : Continuous H₀) (hb : ∀ v, |H₀ v| ≤ 1) :
    (∫ J, spot x (spoke J 0) * H₀ (spoke J t) ∂spinLaw 0) =
      ∫ y, shadow x (meridian t) y * H₀ y := by
  have hi : Integrable (fun J => spot x (spoke J 0) * H₀ (spoke J t)) (spinLaw 0) :=
    multiply (spot_spin x) (hc.measurable.comp (Raw.volume_spoke t).measurable).aestronglyMeasurable
      ⟨1,fun _ => (Real.norm_eq_abs _).trans_le (hb _)⟩
  have hj : Integrable (fun y => shadow x (meridian t) y * H₀ y) :=
    multiply (shadow_int x _) hc.aestronglyMeasurable
      ⟨1,fun _ => (Real.norm_eq_abs _).trans_le (hb _)⟩
  have hk : Integrable (fun J => shadow x (meridian t) (spoke J t) * H₀ (spoke J t))
      (spinLaw 0) := (Raw.volume_spoke t).integrable_comp_of_integrable hj
  refine Eq.trans ?_ (integral_preserving (Raw.volume_spoke t) hj.aestronglyMeasurable)
  refine (integral_prod _ hi).trans (Eq.trans ?_ (integral_prod _ hk).symm)
  apply integral_congr_ae
  filter_upwards [radialLaw_pos 0] with d hd
  simp only [spoke,circle_zero]
  refine (circular (spot_cont x) hc d (meridian t)).trans ?_
  apply integral_congr_ae
  filter_upwards with V
  exact congrArg (· * H₀ (d • frameMap V (circle t)))
    (layer_radial (spot x) (meridian t) V hd).symm

def response (ψ f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  spot x (spoke J 0) * sample ψ f (x-Boltzmann.kick s J)

theorem response_int (hf : Density f) (hp : Probe r ψ) (x : Velocity) (s : ℝ) :
    Integrable (response ψ f x s) (spinLaw 0) := by
  have hc : Continuous (fun J => sample ψ f (x-Boltzmann.kick s J)) :=
    (hp.sample_cont hf).comp (continuous_const.sub (continuous_kick continuous_const continuous_id))
  exact multiply (spot_spin x) hc.aestronglyMeasurable
    ⟨1,fun _ => (Real.norm_eq_abs _).trans_le (sample_unit hf hp _)⟩

theorem response_eq (hf : Density f) (hp : Probe r ψ) (x : Velocity) (s : ℝ) :
    (∫ J, response ψ f x s J ∂spinLaw 0) =
      ∫ y, shadow x (meridian (s/2+π/2)) y * sample ψ f (x-sin (s/2) • y) := by
  have hc : Continuous (fun y => sample ψ f (x-sin (s/2) • y)) :=
    (hp.sample_cont hf).comp (continuous_const.sub (continuous_const.smul continuous_id))
  simp_rw [response,kick_half]
  exact disintegrate x _ hc (fun _ => sample_unit hf hp _)

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
