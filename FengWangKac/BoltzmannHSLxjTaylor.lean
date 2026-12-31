import FengWangKac.BoltzmannHSLxiSmoothed

/-! # Uniform first-order remainders on compact sets -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [FiniteDimensional ℝ E] {F : E → ℝ}

theorem uniform_first (hF : ContDiff ℝ 1 F) (R : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y v : E, ‖y‖ ≤ R → ‖v‖ ≤ δ →
      |F (y-v) - F y + fderiv ℝ F y v| ≤ ε*‖v‖ := by
  have hc := (isCompact_closedBall (0:E) (R+1)).uniformContinuousOn_of_continuous
    (hF.continuous_fderiv le_rfl).continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hc _ hε
  refine ⟨min 1 (δ/2),by positivity,fun y v hy hv => ?_⟩
  have hm (z : E) (hz : z ∈ Metric.closedBall y ‖v‖) :
      ‖fderiv ℝ F z - fderiv ℝ F y‖ ≤ ε := by
    rw [Metric.mem_closedBall] at hz
    rw [← dist_eq_norm]
    refine (hu z ?_ y ?_ ?_).le
    · rw [Metric.mem_closedBall,dist_zero_right]
      have ht := norm_le_norm_add_norm_sub y z
      rw [norm_sub_rev y z] at ht
      rw [← dist_eq_norm] at ht
      linarith [(le_min_iff.mp hv).1]
    · rw [Metric.mem_closedBall,dist_zero_right]
      linarith
    linarith [(le_min_iff.mp hv).2]
  have hb (z : E) (_ : z ∈ Metric.closedBall y ‖v‖) :
      HasFDerivWithinAt (fun x => F x - fderiv ℝ F y x)
        (fderiv ℝ F z - fderiv ℝ F y) (Metric.closedBall y ‖v‖) z :=
    (((hF.differentiable le_rfl z).hasFDerivAt).sub
      (fderiv ℝ F y).hasFDerivAt).hasFDerivWithinAt
  have hr := (convex_closedBall y ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hb hm
    (Metric.mem_closedBall_self (norm_nonneg _)) (y := y-v) (by simp [Metric.mem_closedBall])
  rw [map_sub,show y-v-y = -v by abel,norm_neg,Real.norm_eq_abs] at hr
  convert hr using 2
  abel

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem Coordinates.tail (A : Coordinates H E) (hε : 0 < ε) :
    ∃ K, 0 < K ∧ ∀ h, K < ‖A.drift h‖ → ‖A.drift h‖ ≤ ε * A.cost h := by
  obtain ⟨K,hK,hb⟩ := A.sublinear (ε/2) (by positivity)
  exact ⟨2*K+1,by positivity,fun h hh => by linarith [hb h]⟩

end Transport
end FengWangKac.Boltzmann
