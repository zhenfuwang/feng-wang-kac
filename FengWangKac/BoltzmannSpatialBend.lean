import FengWangKac.BoltzmannSpatialIteration

/-! # Turning estimates inside a variable relative-velocity radius -/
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

def inside (ρ : ℝ) (v : Velocity) := (ball (0:Velocity) ρ).indicator (fun _ => (1:ℝ)) v

theorem inside_nn (ρ : ℝ) (v : Velocity) : 0 ≤ inside ρ v :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem inside_cost (hγ : VerySoft γ) (hρ : 0 < ρ) :
    Expected (spinLaw γ) (fun J => inside ρ (spoke J 0))
      (Morrey.price γ * ρ^(3+γ)) := by
  have hm : Measurable (inside ρ) := measurable_const.indicator measurableSet_ball
  apply spinLaw_expected γ 0 hm
  rw [powerLaw_expected]
  have hp := (Morrey.scaled_price hγ hρ).scale (by positivity : 0 ≤ 1*ρ^γ)
  refine (hp.mono ((measurable_id.norm.pow_const _).mul hm)
    (fun z => mul_nonneg (by positivity) (inside_nn ρ z)) ?_).trans (le_of_eq ?_)
  · intro z
    by_cases hz : z ∈ ball (0:Velocity) ρ
    · rw [inside,indicator_of_mem hz]
      rw [mem_ball,dist_zero_right] at hz
      exact Morrey.local_loss hρ le_rfl hz γ
    rw [inside,indicator_of_notMem hz,mul_zero]
    exact mul_nonneg (by positivity) (localPower_nonneg _ _)
  rw [Real.rpow_add hρ,Real.rpow_ofNat]
  ring

theorem bend_congr (he : f =ᵐ[volume] g) (hs : FoldAngle s) (γ : ℝ) (w : Velocity) :
    Comparison.bend f w s =ᵐ[spinLaw γ] Comparison.bend g w s := by
  have hh : ∀ᵐ z ∂powerLaw γ, f (w-z) = g (w-z) :=
    (show powerLaw γ ≪ volume from withDensity_absolutelyContinuous _ _).ae_le
      ((volume.measurePreserving_sub_left w).quasiMeasurePreserving.ae he)
  have hp : ∀ᵐ J ∂spinLaw γ, f (partner w J) = g (partner w J) :=
    (spinLaw_preserving γ 0).quasiMeasurePreserving.ae hh
  obtain ⟨V,hV,_,_,hv⟩ := gain_transform hs.half_pos γ
  have hu := hV.quasiMeasurePreserving.ae
    (Measure.ae_smul_measure hp (ENNReal.ofReal (gainFactor γ s)))
  filter_upwards [hp,hu] with J hj h'
  rw [hv] at h'
  rw [Comparison.bend,Comparison.bend,hj,h']

theorem small_bend (hg : Bound g M δ) (hd : 0 ≤ δ) (hs : FoldAngle s) (hρ : 0 < ρ)
    (w : Velocity) (J : Spin) :
    Comparison.bend g w s J ≤ M*(s*ρ)^δ * inside ρ (spoke J 0) + rimBend ρ g w s J := by
  have hM := (hg.1 0).1.trans (hg.1 0).2
  have ht := hs.1
  by_cases hz : ρ ≤ |J.1|
  · rw [rimBend,Comparison.rim,if_pos hz]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (inside_nn _ _))
  have he : spoke J 0 ∈ ball (0:Velocity) ρ := by
    rw [mem_ball,dist_zero_right,spoke_norm]
    exact lt_of_not_ge hz
  rw [inside,indicator_of_mem he,mul_one,rimBend,Comparison.rim,if_neg hz,add_zero]
  refine (hg.2 _ _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) ?_ hd) hM)
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (angle_kick hs J).trans (mul_le_mul_of_nonneg_left (le_of_not_ge hz) ht.le)

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
