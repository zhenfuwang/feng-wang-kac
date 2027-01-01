import FengWangKac.BoltzmannSpatialPointOrder

/-! # A sharp Hölder exponent for the collision integral -/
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

def optimalFee (γ ν₀ D M δ : ℝ) := 2*amount γ M * angularFee D ν₀ δ

theorem optimalFee_nn (hb : PowerAngles b β ν₀ (π/2) l D) (hd : ν₀ < δ)
    (hu : ν₀ < 1) (hm : 0 < M) (γ : ℝ) : 0 ≤ optimalFee γ ν₀ D M δ :=
  mul_nonneg (mul_nonneg zero_le_two (amount_nn hm _)) (angularFee_pos hb hd hu).le

theorem sharp_holder (hf : Profile f M δ) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hd : ν₀ < δ) (hr : ‖v-w‖ ≤ 1) :
    |Boltzmann.Q (full b γ) f f v - Boltzmann.Q (full b γ) f f w| ≤
      optimalFee γ ν₀ D M δ*‖v-w‖^(δ-ν₀) := by
  have hu := hd.trans hf.exponent.2
  by_cases hv : v = w
  · rw [hv,sub_self,abs_zero]
    exact mul_nonneg (optimalFee_nn hb hd hu hf.pos _) (by positivity)
  have hp := norm_sub_pos_iff.mpr hv
  obtain ⟨_,hi,he⟩ := physical hf hγ hb hd v
  obtain ⟨_,hj,he'⟩ := physical hf hγ hb hd w
  have hM := mul_nonneg zero_le_two (amount_nn hf.pos γ)
  have hm := (capped_moment hb hd hu ⟨hp,hr⟩).scale hM
  rw [he,he',← integral_sub hi hj,optimalFee,mul_assoc]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (hi.sub hj).abs hm.integrable ?_).trans hm.le)
  filter_upwards [angleMeasure_range hb.folded] with s hs
  change _ ≤ 2*amount γ M * min (s^δ) (‖v-w‖^δ)
  rw [mul_min_of_nonneg _ _ hM]
  refine le_min ?_ (fixed_shift hf hγ hs ⟨hp,by linarith⟩)
  exact (abs_sub _ _).trans ((add_le_add (fixed_bound hf hγ hs v).2
    (fixed_bound hf hγ hs w).2).trans_eq (by ring))

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
