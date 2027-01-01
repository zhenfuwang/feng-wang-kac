import FengWangKac.BoltzmannUniformScoreDerivative

/-! # A finite difference bound using only the mass and the Gaussian lower bound -/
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

theorem translated_log (hf : LogSlice f c C a A L) (x ξ : Velocity) (e : Direction)
    (t s : ℝ) :
    Integrable (fun y => shadow x e (y-s • ξ)*logDensity f (x+t • y)) ∧
      averageLog f x ξ e t s = ∫ y, shadow x e (y-s • ξ)*logDensity f (x+t • y) := by
  let F := fun y => shadow x e y*logDensity f (track x ξ t s y)
  have hh : Integrable F :=
    shadow_times ((log_cont hf).comp (show Continuous (track x ξ t s) by unfold track; fun_prop)) x e
  have h₁ := hh.comp_sub_right (s • ξ)
  have h₂ : (∫ y, F (y-s • ξ)) = ∫ y, F y := integral_sub_right_eq_self F (s • ξ)
  simp only [F,track,sub_add_cancel] at h₁ h₂
  exact ⟨h₁,h₂.symm⟩

theorem log_change (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (ht : |t| ∈ Ioc (0:ℝ) 1) (hx : 1+‖x‖ ≤ X)
    (hs : ‖s • ξ‖ ≤ 1) (e : Direction) :
    |averageLog f x ξ e t s - averageLog f x ξ e t 0| ≤
      18*‖s • ξ‖*bill c₀ A₀ X t := by
  let E := closedBall (0:Velocity) (10*X)
  let P := fun y => |logDensity f (x+t • y)|
  have hi : IntegrableOn P E :=
    ((log_cont hf).comp (show Continuous (fun y => x+t • y) by fun_prop)).abs.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  obtain ⟨hi₁,h₁⟩ := translated_log hf x ξ e t s
  obtain ⟨hi₂,h₂⟩ := translated_log hf x ξ e t 0
  have hE : MeasurableSet E := measurableSet_closedBall
  rw [h₁,h₂,← integral_sub hi₁ hi₂]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (hi₁.sub hi₂).abs ((hi.integrable_indicator hE).const_mul (18*‖s • ξ‖)) ?_).trans ?_)
  · intro y
    simp only [Pi.sub_apply,zero_smul,sub_zero,← sub_mul,abs_mul]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      have hh := shadow_lip x e (y-s • ξ) y
      rw [sub_right_comm,sub_self,zero_sub,norm_neg] at hh
      exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    rw [indicator_of_notMem hy,mul_zero]
    have hy' : 10*X < ‖y‖ := by simpa [E,mem_closedBall,dist_zero_right] using hy
    have h₃ : 8*(1+‖x‖) < ‖y-s • ξ‖ := by
      linarith only [hs,hx,hy',norm_nonneg x,norm_sub_norm_le y (s • ξ)]
    rw [shadow_zero h₃,shadow_zero (by linarith [norm_nonneg x] : 8*(1+‖x‖) < ‖y‖),
      sub_self,abs_zero,zero_mul]
  rw [integral_const_mul,integral_indicator hE]
  exact mul_le_mul_of_nonneg_left (log_bill hf hc ha hl ht hx) (by positivity)

theorem averaged_score (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (ht : |t| ∈ Ioc (0:ℝ) 1) (hx : 1+‖x‖ ≤ X)
    (ξ : Velocity) (e : Direction) :
    |t| * |∫ y, shadow x e y * ⟪logGradient f (x + t • y), ξ⟫_ℝ| ≤
      18*‖ξ‖*bill c₀ A₀ X t := by
  have hX : 0 < X := by linarith [norm_nonneg x]
  rw [← abs_mul,← Real.norm_eq_abs]
  refine (score_deriv hf x ξ e t).le_of_lip' (by unfold bill; positivity) ?_
  have hh : ContinuousAt (fun s : ℝ => ‖s • ξ‖) 0 := by fun_prop
  filter_upwards [hh.eventually (gt_mem_nhds (by simp : ‖(0:ℝ) • ξ‖ < 1))] with s hs
  rw [Real.norm_eq_abs,sub_zero]
  exact (log_change hf hc ha hl ht hx (le_of_lt hs) e).trans_eq (by rw [norm_smul]; ring)

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
