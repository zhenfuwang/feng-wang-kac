import FengWangKac.BoltzmannSpatialShadow

/-! # Centering the smoothed sample under a translated conditional profile -/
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

theorem local_change (hf : Profile f M δ) (hr : 0 < r) (hy : ‖x-y‖+r ≤ R) :
    |sample (cone r) f y - area r*f x| ≤ (π*4/3*r^3)*(M*R^δ) := by
  have hi := (cone_integrable hr).comp_sub_right y
  have hR : 0 < R := by linarith [norm_nonneg (x-y)]
  have hm := hf.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (area_upper hr) (by positivity : 0 ≤ M*R^δ))
  have he : area r = ∫ v, cone r (v-y) := (integral_sub_right_eq_self (cone r) y).symm
  simp only [sample,he,← integral_mul_const]
  have hj := (probe_cone hr).int hf.toDensity y
  rw [← integral_sub hj (hi.mul_const _)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hj.sub (hi.mul_const _)).abs) (hi.mul_const _) fun v => ?_)
  dsimp only
  rw [← mul_sub,abs_mul,abs_of_nonneg (cone_mem hr _).1]
  rcases le_total r ‖v-y‖ with hw|hw
  · simp [cone_zero hr hw]
  have hv := (norm_sub_le_norm_sub_add_norm_sub v y x).trans
    (by rw [norm_sub_rev y x]; linarith : ‖v-y‖+‖y-x‖ ≤ R)
  exact mul_le_mul_of_nonneg_left ((hf.change v x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv hf.exponent.1) hm.le))
      (cone_mem hr _).1

def focus (χ f : Velocity → ℝ) (x : Velocity) (r t C : ℝ) (z : Velocity) :=
  χ z * (sample (cone r) f (x-t • z) - C)

theorem focus_int (hi : Integrable χ) (hf : Density f) (hr : 0 < r)
    (x : Velocity) (t C : ℝ) : Integrable (focus χ f x r t C) := by
  have hc := ((probe_cone hr).sample_cont hf).comp
    (show Continuous (fun z : Velocity => x-t • z) from
      continuous_const.sub (continuous_const.smul continuous_id))
  refine multiply hi (hc.sub continuous_const).aestronglyMeasurable ⟨1+|C|,fun z => ?_⟩
  exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans
    (add_le_add (sample_unit hf (probe_cone hr) _) le_rfl))

theorem centered_gap (hi : Integrable χ) (hf : Density f) (hr : 0 < r)
    (x h : Velocity) (C : ℝ) :
    (∫ z, χ z * sample (LocalMass.gap r h) f (x-t • z)) =
      ∫ z, focus χ f x r t C z - focus χ f (x+h) r t C (z+t⁻¹ • h) := by
  have h₁ := focus_int hi hf hr x t C
  have h₂ := focus_int hi hf hr (x+h) t C
  rw [integral_sub h₁ (h₂.comp_add_right _),integral_add_right_eq_self,← integral_sub h₁ h₂]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have he := gap_sample hf hr (x-t • z) (x+h-t • z)
  rw [show x+h-t • z - (x-t • z) = h by abel] at he
  dsimp only [focus]
  rw [he]
  ring

theorem focus_sub (ht : 0 < t) (x h z : Velocity) (r C : ℝ) (χ f : Velocity → ℝ) :
    focus χ f x r t C z - focus χ f (x+h) r t C (z+t⁻¹ • h) =
      (χ z - χ (z+t⁻¹ • h)) * (sample (cone r) f (x-t • z)-C) := by
  rw [focus,focus,smul_add,smul_inv_smul₀ ht.ne',
    show x+h-(t • z+h)=x-t • z by abel,sub_mul]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
