import FengWangKac.BoltzmannSpatialPointHolder

/-! # Transfer of pointwise spatial moduli to translated cone averages -/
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

theorem sample_translate (hi : Integrable f) (hr : 0 < r) (x : Velocity) :
    Integrable (fun v => cone r v * f (v+x)) ∧
      sample (cone r) f x = ∫ v, cone r v * f (v+x) := by
  have hh := ((probe_cone hr).int_of_integrable hi x).comp_add_right x
  have he : (∫ v, cone r (v+x-x) * f (v+x)) = ∫ v, cone r (v-x)*f v :=
    integral_add_right_eq_self (fun v => cone r (v-x) * f v) x
  simp only [add_sub_cancel_right] at hh he
  exact ⟨hh,he.symm⟩

theorem flat_of_modulus (hi : Integrable f) (he : f =ᵐ[volume] g) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hg : ∀ x y, ‖x-y‖ ≤ 1 → |g x-g y| ≤ C*‖x-y‖^δ) (X : ℝ) :
    Flat f X C Flow.radius δ := by
  intro r hr x _ y _ hd
  have hu := hr.2.trans radius_le
  have hp := hr.1
  obtain ⟨hi₁,h₁⟩ := sample_translate (hi.congr he) hp x
  obtain ⟨hi₂,h₂⟩ := sample_translate (hi.congr he) hp y
  rw [mean,mean,← sub_div,abs_div,abs_of_pos (area_pos hp),div_le_iff₀ (area_pos hp),
    same_sample he _ x,same_sample he _ y,h₁,h₂,← integral_sub hi₁ hi₂,
    mul_comm (C*r^δ),LocalMass.area,← integral_mul_const]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hi₁.sub hi₂).abs ((cone_integrable hp).mul_const _) fun v => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (cone_mem hp _).1]
  refine mul_le_mul_of_nonneg_left
    ((hg _ _ (by rw [add_sub_add_left_eq_sub]; exact hd.trans hu)).trans ?_) (cone_mem hp _).1
  rw [add_sub_add_left_eq_sub]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd hδ) hC

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
