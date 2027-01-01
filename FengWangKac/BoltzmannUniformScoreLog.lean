import FengWangKac.BoltzmannSpatialShadow
import FengWangKac.BoltzmannWeightedEndpointAlternative

/-! # Local control of the logarithm at an arbitrarily small velocity scale -/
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

theorem logarithm (hf : PositiveDensity f) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (v : Velocity) :
    |logDensity f v| ≤ f v + (|log c₀|+A₀*‖v‖^2) := by
  have hp := hf.pos v
  have he := Real.log_le_log (by unfold bell; positivity : 0 < bell c₀ A₀ v) (hl v)
  rw [bell,Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at he
  unfold logDensity
  exact abs_le.mpr ⟨by linarith only [hp,he,neg_le_abs (log c₀)],
    (Real.log_le_self hp.le).trans (le_add_of_nonneg_right (by positivity))⟩

theorem affine_mass (hf : PositiveDensity f) (x : Velocity) (t : ℝ) :
    (∫ y : Velocity, f (x+t • y)) = (|t|^3)⁻¹ := by
  have he := Measure.integral_comp_smul volume (fun y => f (x+y)) t
  rw [integral_add_left_eq_self,hf.mass,smul_eq_mul,mul_one,abs_inv,abs_pow] at he
  simpa only [Velocity,finrank_euclideanSpace_fin] using he

theorem log_cont (hf : LogSlice f c C a A L) : Continuous (logDensity f) :=
  hf.continuous.log fun v => (hf.density.pos v).ne'

theorem log_norm (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (ht : |t| ≤ 1) (hx : 1+‖x‖ ≤ X)
    (hy : ‖y‖ ≤ 10*X) :
    |logDensity f (x+t • y)| ≤ f (x+t • y) + (|log c₀| + A₀*(11*X)^2) := by
  have hs : ‖t • y‖ ≤ ‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hh := (norm_add_le x (t • y)).trans (add_le_add le_rfl hs)
  exact (logarithm hf.density hc ha hl _).trans (add_le_add le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (by linarith : ‖x+t • y‖ ≤ 11*X) _) ha.le)))

def bill (c₀ A₀ X t : ℝ) :=
  (|t|^3)⁻¹ + (π*4/3*(10*X)^3) * (|log c₀|+A₀*(11*X)^2)

theorem log_bill (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (ht : |t| ∈ Ioc (0:ℝ) 1) (hx : 1+‖x‖ ≤ X) :
    (∫ y in closedBall (0:Velocity) (10*X), |logDensity f (x+t • y)|) ≤ bill c₀ A₀ X t := by
  have hX : 0 < X := by linarith [norm_nonneg x]
  have hi : Integrable (fun y : Velocity => f (x+t • y)) :=
    (hf.density.integrable.comp_add_left x).comp_smul (abs_pos.mp ht.1)
  have hj : IntegrableOn (fun _ : Velocity => |log c₀|+A₀*(11*X)^2) (closedBall 0 (10*X)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hi.integrableOn.add hj) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [mem_closedBall,dist_zero_right] at hy
    exact log_norm hf hc ha hl ht.2 hx hy
  simp only [Pi.add_apply]
  rw [integral_add hi.integrableOn hj,setIntegral_const,smul_eq_mul,
    volume_velocity_ball _ (by positivity : 0 ≤ 10*X),bill,← affine_mass hf.density x t]
  exact add_le_add (setIntegral_le_integral hi (ae_of_all _ fun _ => (hf.density.pos _).le)) le_rfl

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
