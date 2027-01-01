import FengWangKac.BoltzmannSpatialAxis

/-! # Conditional profiles on a ray and coupling of neighboring directions -/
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

def layer (χ : Velocity → ℝ) (e : Direction) (y : Velocity) :=
  average χ e (speed (y,0)) (align e (Boltzmann.incoming (y,0)))

theorem layer_eq (χ : Velocity → ℝ) (e : Direction) (y : Velocity)
    (hV : frameMap V e = Boltzmann.incoming (y,0)) :
    layer χ e y = average χ e (speed (y,0)) V :=
  average_eq ((aligned _ _).trans hV.symm) χ _

theorem layer_radial (χ : Velocity → ℝ) (e : Direction) (V : Frame) (hd : 0 < d) :
    layer χ e (d • frameMap V e) = average χ e d V := by
  have he : speed (d • frameMap V e,0) = d := by
    simp [speed,relative,norm_smul,abs_of_pos hd]
  have hh : frameMap V e = Boltzmann.incoming (d • frameMap V e,0) := by
    rw [incoming_eq (he.symm ▸ hd.ne'),he,relative,sub_zero,inv_smul_smul₀ hd.ne']
  rw [layer_eq χ e _ hh,he]

theorem avg_int (hc : Continuous χ) (e : Direction) (d : ℝ) (V : Frame) :
    Integrable (fun A : around e => χ (d • frameMap (V*A) pole)) (roll e) := by
  have hm : Continuous (fun A : around e => χ (d • frameMap (V*A) pole)) :=
    hc.comp (continuous_const.smul (frame_apply_continuous.comp
      ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)))
  exact hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem layer_lip (hc : Continuous χ) (hl : ∀ u v, |χ u-χ v| ≤ 2*‖u-v‖)
    (e : Direction) (y z : Velocity) : |layer χ e y-layer χ e z| ≤ 18*‖y-z‖ := by
  obtain ⟨R,he,hr⟩ := near_turn_pair (z,0) (y,0)
  obtain ⟨U,rfl⟩ := frame_surjective R
  let V := align e (Boltzmann.incoming (z,0))
  have hv : frameMap V e = Boltzmann.incoming (z,0) := aligned _ _
  have hw : frameMap (U*V) e = Boltzmann.incoming (y,0) := by rw [frame_mul,hv,he]
  rw [layer_eq χ e _ hw,layer_eq χ e _ hv,average,average,
    ← integral_sub (avg_int hc _ _ _) (avg_int hc _ _ _)]
  refine abs_integral_le_integral_abs.trans ?_
  have ha := ((avg_int hc e (speed (y,0)) (U*V)).sub
    (avg_int hc e (speed (z,0)) V)).abs
  refine (integral_mono ha (integrable_const (18*‖y-z‖)) fun A => ?_).trans_eq (by simp)
  have hh := hr (rotate (V*A) pole)
  simp only [relative,sub_zero] at hh
  simp only [Pi.sub_apply,mul_assoc]
  exact (hl _ _).trans ((mul_le_mul_of_nonneg_left hh zero_le_two).trans_eq (by ring))

theorem layer_cont (hc : Continuous χ) (hl : ∀ u v, |χ u-χ v| ≤ 2*‖u-v‖)
    (e : Direction) : Continuous (layer χ e) := by
  apply LipschitzWith.continuous (K := 18)
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simpa [Real.dist_eq,dist_eq_norm] using layer_lip hc hl e y z

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
