import FengWangKac.BoltzmannUniformScoreJoint
import FengWangKac.BoltzmannFisherCreationEstimate

/-! # A translated local mass with a uniform integral in the velocity variable -/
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

def average (ρ : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  ∫ y in closedBall (0:Velocity) 20, f (x+ρ • y)

theorem average_nn (hf : PositiveDensity f) (ρ : ℝ) (x : Velocity) :
    0 ≤ average ρ f x := integral_nonneg (fun _ => (hf.pos _).le)

def unitVolume : ℝ := π*4/3*20^3

theorem unitVolume_pos : 0 < unitVolume := by unfold unitVolume; positivity

theorem average_total (hf : LogSlice f c C a A L) (ρ : ℝ) :
    Expected volume (average ρ f) unitVolume := by
  let μ := (volume.restrict (closedBall (0:Velocity) 20))
  have hi : Expected μ (fun _ => 1) unitVolume := by
    refine ⟨integrableOn_const measure_closedBall_lt_top.ne,?_⟩
    unfold μ
    rw [setIntegral_const,smul_eq_mul,mul_one,
      volume_velocity_ball _ (by norm_num : (0:ℝ) ≤ 20)]
    exact le_rfl
  have hc : Continuous (fun p : Velocity × Velocity => f (p.2 + ρ • p.1)) :=
    hf.continuous.comp (by fun_prop)
  have h : Expected (μ.prod volume) (fun p => f (p.2 + ρ • p.1)) unitVolume :=
    Temporal.joint hc.measurable (fun _ => (hf.density.pos _).le) hi (ae_of_all _ fun y =>
      ⟨hf.density.integrable.comp_add_right (ρ • y),
       (integral_add_right_eq_self f (ρ • y)).trans_le hf.density.mass.le⟩)
  exact ⟨h.integrable.integral_prod_right,
    (integral_prod_symm _ h.integrable).symm.trans_le h.le⟩

theorem average_compare (hf : LogSlice f c C a A L) (hρ : 0 < ρ)
    (ht : 0 < |t|) (hc : |t| * X ≤ ρ) (x : Velocity) :
    (∫ y in closedBall (0:Velocity) (20*X), f (x+t • y)) ≤
      (|t/ρ|^3)⁻¹ * average ρ f x := by
  let F := (closedBall (0:Velocity) 20).indicator (fun v => f (x+ρ • v))
  have hi : Integrable F :=
    ((hf.continuous.comp (show Continuous (fun v => x+ρ • v) by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have h : Integrable (fun y => F ((t/ρ) • y)) :=
    hi.comp_smul (div_ne_zero (abs_pos.mp ht) hρ.ne')
  have he : (∫ y, F ((t/ρ) • y)) = (|t/ρ|^3)⁻¹ * average ρ f x := by
    have hh := Measure.integral_comp_smul volume F (t/ρ)
    rw [smul_eq_mul,abs_inv,abs_pow] at hh
    simpa only [F,Velocity,finrank_euclideanSpace_fin,integral_indicator measurableSet_closedBall,
      average] using hh
  rw [← he]
  refine le_trans ?_ (setIntegral_le_integral h (ae_of_all _ fun _ =>
    indicator_nonneg (fun _ _ => (hf.density.pos _).le) _)
    (s := closedBall (0:Velocity) (20*X)))
  refine le_of_eq (setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_)
  have hm : (t/ρ) • y ∈ closedBall (0:Velocity) 20 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hρ,
      div_mul_eq_mul_div,div_le_iff₀ hρ]
    rw [mem_closedBall,dist_zero_right] at hy
    linarith only [hc,mul_le_mul_of_nonneg_left hy ht.le]
  unfold F
  rw [indicator_of_mem hm,smul_smul,mul_div_cancel₀ t hρ.ne']

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
