import FengWangKac.BoltzmannRapidFisherLog

/-! # An inverse first power for the signed score averages -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RapidFisher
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
open UniformScore
variable {X₁ S₀ X₂ Y₀ : ℝ}

theorem log_bound (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hρ : 0 < ρ) (ht : |t| ∈ Ioc (0:ℝ) 1)
    (hX : 1 ≤ X) (hx : 1+‖x‖ ≤ 2*X) (h : Window ρ X n t) :
    (∫ y in closedBall (0:Velocity) (10*(2*X)), |logDensity f (x+t • y)|) ≤
      price c₀ A₀ * X^(5+n*3) * scale ρ f x := by
  rw [show 10*(2*X) = 20*X by ring]
  have hp := zero_lt_one.trans_le hX
  have hz := scale_one hf.density ρ x
  have hw := zero_lt_one.trans_le hz
  let Z := scale ρ f x
  have hi : Integrable (fun y : Velocity => f (x+t • y)) :=
    (hf.density.integrable.comp_add_left x).comp_smul (abs_pos.mp ht.1)
  have hj : IntegrableOn (fun _ : Velocity => 4*Z+|log c₀|+A₀*(22*X)^2)
      (closedBall 0 (20*X)) := integrableOn_const measure_closedBall_lt_top.ne
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((hi.div_const (Z^4)).integrableOn.add hj) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [mem_closedBall,dist_zero_right] at hy
    exact point_log hf.density hc ha hl ht.2 hx hy hz
  simp only [Pi.add_apply]
  rw [integral_add (hi.div_const (Z^4)).integrableOn hj,setIntegral_const,smul_eq_mul,
    volume_velocity_ball _ (by positivity : 0 ≤ 20*X),integral_div]
  refine le_trans (add_le_add ?_ le_rfl) (log_algebra hX hz ha c₀ n)
  exact (div_le_iff₀ (pow_pos hw 4)).mpr (local_mass hf hρ ht.1 hX h x)

def legPrice (c₀ A₀ X ρ Z : ℝ) (n : ℕ) :=
  18 * (4 / (ρ/X^n)) * (price c₀ A₀ * X^(5+n*3) * Z)

theorem signed (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hρ : 0 < ρ) (ht : 1 ≤ 4/(ρ/X^n) * |t|)
    (ht' : |t| ≤ 1) (hX : 1 ≤ X) (hx : 1+‖x‖ ≤ 2*X) (h : Window ρ X n t)
    (ξ : Velocity) (s : ℝ) :
    |∫ J, UniformScore.leg f x ξ t s J ∂spinLaw 0| ≤
      ‖ξ‖ * legPrice c₀ A₀ X ρ (scale ρ f x) n := by
  have hp := zero_lt_one.trans_le hX
  have hw := zero_lt_one.trans_le (scale_one hf.density ρ x)
  have hm := price_pos c₀ ha
  have hr : 0 < 4/(ρ/X^n) := by positivity
  have hh := pos_of_mul_pos_right (zero_lt_one.trans_le ht) hr.le
  have hb := log_bound hf hc ha hl hρ ⟨hh,ht'⟩ hX hx h
  have he := leg_local hf (by positivity) hb hx ξ s
  refine (le_mul_of_one_le_left (abs_nonneg _) ht).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he hr.le).trans_eq (by unfold legPrice; ring)

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
