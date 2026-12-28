import FengWangKac.BoltzmannFisherUniform
import FengWangKac.SharpSmoothCalculus
import FengWangKac.SharpSmoothProfile

/-! # Compact convolution of the logarithm and a uniform bound for its first derivative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher
namespace Approximation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}

theorem velocity_shift (hr : r ∈ Ioc (0:ℝ) 1) (hy : ‖y‖ ≤ 1)
    (hv : v ∈ energyBall R) : v-r • y ∈ energyBall (4*R) := by
  change linearEnergy v ≤ R at hv
  change linearEnergy (v-r • y) ≤ 4*R
  have he := pow_le_pow_left₀ (bracket_pos _).le (bracket_shift hr.1 hr.2 v y hy) 2
  rw [mul_pow,bracket_sq,bracket_sq] at he
  unfold linearEnergy at *
  linarith only [hv,he]

theorem smooth_difference (hc : Continuous ψ) (r : ℝ) (v w : Velocity)
    (hh : ∀ y : Velocity, ‖y‖ ≤ 1 → ‖ψ (v-r • y)-ψ (w-r • y)‖ ≤ K) :
    ‖smooth r ψ v - smooth r ψ w‖ ≤ K := by
  have hi := smooth_integrable hc r v
  have hj := smooth_integrable hc r w
  rw [smooth,smooth,← integral_sub hi hj]
  refine (norm_integral_le_of_norm_le (kernel_integrable.mul_const K)
    (ae_of_all _ fun y => ?_)).trans_eq (by rw [integral_mul_const,kernel_mass,one_mul])
  by_cases hy : Sharp.kernel y = 0
  · simp [hy]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Sharp.kernel_nonneg y)]
  exact mul_le_mul_of_nonneg_left (hh y (kernel_support y (subset_tsupport _ hy))) (Sharp.kernel_nonneg y)

theorem smoothed_first (hc : LogControl f L) (hr : r ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    ‖fderiv ℝ (smooth r (logDensity f)) v‖ ≤ 4*L * bracket v := by
  have hl := hc.nonneg
  have hd := log_c1 hc
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := bracket_pos v; positivity) ?_
  intro p
  rw [smooth_derivative hd hr.1]
  have hm := (hd.continuous_fderiv le_rfl).clm_apply (continuous_const (y := p))
  rw [← sub_zero (smooth r _ v)]
  refine smooth_dist_le hm r v 0 (4*L*bracket v * ‖p‖) ?_
  intro y hy
  rw [sub_zero]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((hc.first _).trans ?_) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left (bracket_shift hr.1 hr.2 v y hy) hl,
    mul_nonneg hl (bracket_pos v).le]

end Approximation
end Fisher

end FengWangKac.Boltzmann
