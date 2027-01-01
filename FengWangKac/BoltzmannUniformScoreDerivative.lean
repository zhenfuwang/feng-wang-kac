import FengWangKac.BoltzmannUniformScoreLog

/-! # Differentiating a local average of the logarithm -/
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

theorem support (x : Velocity) (e : Direction) : HasCompactSupport (shadow x e) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Velocity) (8*(1+‖x‖)))
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hy (shadow_zero h e))

theorem shadow_times (hc : Continuous g) (x : Velocity) (e : Direction) :
    Integrable (fun y => shadow x e y * g y) :=
  ((shadow_cont x e).mul hc).integrable_of_hasCompactSupport (support x e).mul_right

def track (x ξ : Velocity) (t s : ℝ) (y : Velocity) := x + t • (y+s • ξ)

def averageLog (f : Velocity → ℝ) (x ξ : Velocity) (e : Direction) (t s : ℝ) :=
  ∫ y, shadow x e y * logDensity f (track x ξ t s y)

theorem track_deriv (x ξ y : Velocity) (s t : ℝ) :
    HasDerivAt (fun r => track x ξ t r y) (t • ξ) s := by
  simpa [track] using ((((hasDerivAt_id' s).smul_const ξ).const_add y).const_smul t).const_add x

theorem score_deriv (hf : LogSlice f c C a A L) (x ξ : Velocity) (e : Direction) (t : ℝ) :
    HasDerivAt (averageLog f x ξ e t)
      (t * ∫ y, shadow x e y * ⟪logGradient f (x + t • y), ξ⟫_ℝ) 0 := by
  let G := fun r y => ⟪logGradient f (track x ξ t r y),t • ξ⟫_ℝ
  have hg : Continuous (Function.uncurry G) :=
    ((logGradient_cont hf).comp (show Continuous (fun z : ℝ × Velocity =>
      track x ξ t z.1 z.2) by unfold track; fun_prop)).inner continuous_const
  have hk : IsCompact ((closedBall (0:ℝ) 1) ×ˢ tsupport (shadow x e)) :=
    (isCompact_closedBall _ _).prod (support x e).isCompact
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  have hu (s : ℝ) : Integrable (fun y => shadow x e y * logDensity f (track x ξ t s y)) :=
    shadow_times ((log_cont hf).comp (show Continuous (track x ξ t s) by unfold track; fun_prop)) x e
  have hi : HasDerivAt (averageLog f x ξ e t)
      (∫ y, shadow x e y * G 0 y) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y => shadow x e y * logDensity f (track x ξ t s y))
      (F' := fun s y => shadow x e y * G s y) (μ := volume) zero_lt_one
      (Eventually.of_forall fun r => (hu r).aestronglyMeasurable) (hu 0)
      ((shadow_cont x e).mul (hg.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      ?_ ((shadow_int x e).norm.mul_const K) ?_).2
    · filter_upwards with y r hr
      by_cases hy : shadow x e y = 0
      · simp [hy]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hK (r,y) ⟨ball_subset_closedBall hr,subset_tsupport _ hy⟩) (norm_nonneg _)
    filter_upwards with y r _
    exact (log_deriv hf (track_deriv x ξ y r t)).const_mul _
  simp only [G,track,zero_smul,add_zero,real_inner_smul_right] at hi
  rw [← integral_const_mul]
  simp_rw [mul_left_comm t (shadow _ _ _)]
  exact hi

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
