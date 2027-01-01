import FengWangKac.BoltzmannUniformScoreShift

/-! # Lifting the averaged score estimate to any spoke of the collision frame -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace UniformScore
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
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}

theorem test_integrable (x : Velocity) (t : ℝ) (hc : Continuous H₀) :
    Integrable (fun J => spot x (spoke J 0) * H₀ (spoke J t)) (spinLaw 0) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Velocity) (8*(1+‖x‖))).exists_bound_of_continuousOn
    hc.continuousOn
  have hm := ((spot_cont x).measurable.comp (Raw.volume_spoke 0).measurable).mul
    (hc.measurable.comp (Raw.volume_spoke t).measurable)
  refine ((spot_spin x).norm.mul_const K).mono' hm.aestronglyMeasurable ?_
  filter_upwards with J
  rw [norm_mul]
  by_cases hz : spot x (spoke J 0) = 0
  · simp [hz]
  refine mul_le_mul_of_nonneg_left (hK _ ?_) (norm_nonneg _)
  rw [mem_closedBall,dist_zero_right,spoke_norm]
  exact le_of_not_gt fun h => hz (spot_zero (by rwa [spoke_norm]))

theorem disintegrate_test (x : Velocity) (t : ℝ) (hc : Continuous H₀) :
    (∫ J, spot x (spoke J 0) * H₀ (spoke J t) ∂spinLaw 0) =
      ∫ y, shadow x (meridian t) y * H₀ y := by
  have hi := test_integrable x t hc
  have hj := shadow_times hc x (meridian t)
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

def leg (f : Velocity → ℝ) (x ξ : Velocity) (t s : ℝ) (J : Spin) :=
  spot x (spoke J 0) * ⟪logGradient f (x + t • spoke J s),ξ⟫_ℝ

theorem leg_cont (hf : LogSlice f c C a A L) (x ξ : Velocity) (t : ℝ) :
    Continuous (fun y : Velocity => ⟪logGradient f (x + t • y),ξ⟫_ℝ) :=
  ((logGradient_cont hf).comp (continuous_const.add
    (continuous_const.smul continuous_id))).inner continuous_const

theorem leg_integrable (hf : LogSlice f c C a A L) (x ξ : Velocity) (t s : ℝ) :
    Integrable (leg f x ξ t s) (spinLaw 0) :=
  test_integrable x s (leg_cont hf x ξ t)

theorem leg_bound (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (ht : |t| ∈ Ioc (0:ℝ) 1) (hx : 1+‖x‖ ≤ X)
    (ξ : Velocity) (s : ℝ) :
    |t| * |∫ J, leg f x ξ t s J ∂spinLaw 0| ≤ 18*‖ξ‖*bill c₀ A₀ X t := by
  unfold leg
  rw [disintegrate_test x s (leg_cont hf x ξ t)]
  exact averaged_score hf hc ha hl ht hx ξ _

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
