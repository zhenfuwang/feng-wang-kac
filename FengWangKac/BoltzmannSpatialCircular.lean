import FengWangKac.BoltzmannSpatialAxis

/-! # Averaging a displaced observable over a fixed axis at each radius -/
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

theorem frame_ct (d : ℝ) (e : Direction) :
    Continuous (fun V => d • frameMap V e) :=
  continuous_const.smul (frame_apply_continuous.comp
    (continuous_id.prodMk continuous_const))

theorem circular (hc : Continuous χ) (hH : Continuous H₀) (d : ℝ) (e : Direction) :
    (∫ V, χ (d • frameMap V pole) * H₀ (d • frameMap V e) ∂uniformFrame) =
    ∫ V, average χ e d V * H₀ (d • frameMap V e) ∂uniformFrame := by
  let F := fun V : Frame => χ (d • frameMap V pole) * H₀ (d • frameMap V e)
  have hF : Continuous F := (hc.comp (frame_ct _ _)).mul (hH.comp (frame_ct _ _))
  have hm : Continuous (fun z : Frame × around e => F (z.1*z.2)) :=
    hF.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  have hi := hm.integrable_of_hasCompactSupport (μ := uniformFrame.prod (roll e))
    (HasCompactSupport.of_compactSpace _)
  have he (A : around e) : (∫ V, F (V*A) ∂uniformFrame) =
      ∫ V, F V ∂uniformFrame := integral_mul_right_eq_self _ _
  have hw (V : Frame) : (∫ A : around e, F (V*A) ∂roll e) =
      average χ e d V * H₀ (d • frameMap V e) := by
    rw [average,← integral_mul_const]
    apply integral_congr_ae
    refine ae_of_all _ fun A => ?_
    have hp : frameMap (A:Frame) e = e := A.property
    dsimp only [F]
    rw [frame_mul V _ (e:Velocity),hp]
  have hj := (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)
  simp_rw [he,hw] at hj
  simpa [F] using hj

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
