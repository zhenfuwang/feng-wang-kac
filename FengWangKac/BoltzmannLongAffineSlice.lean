import FengWangKac.BoltzmannLongAffine

/-! # Transport of local Lipschitz control of the logarithmic gradient -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem affine_energy (w : Velocity) (hr : 0 < r) (hv : v ∈ energyBall R) :
    affineVelocity w r v ∈ energyBall (affineFactor w r ^ 2 * R) := by
  have hh := pow_le_pow_left₀ (bracket_pos _).le (affine_bracket w v hr) 2
  rw [mul_pow,bracket_sq,bracket_sq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))

theorem affine_sub (w v z : Velocity) (hr : 0 < r) :
    ‖affineVelocity w r v - affineVelocity w r z‖ = r*‖v-z‖ := by
  rw [affineVelocity,affineVelocity,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,Real.norm_of_nonneg hr.le]

def affineLogBound (w : Velocity) (r L : ℝ) :=
  r*L*affineFactor w r + r^2*L*(affineFactor w r)^2

theorem affine_control (hf : LogSlice f c C a A L) (hr : 0 < r) (w : Velocity) :
    LogControl (rescale w r f) (affineLogBound w r L) := by
  have hs := affine_one w hr
  have hp := one_pos.trans_le hs
  have hl := hf.logControl.nonneg
  refine ⟨by unfold affineLogBound; positivity,fun v => (affine_log hf hr w v).differentiableAt,
    fun v => ?_,fun R hR v hv z hz => ?_⟩
  · rw [(affine_log hf hr w v).fderiv,norm_smul,Real.norm_of_nonneg hr.le]
    have hh := mul_le_mul_of_nonneg_left ((hf.logControl.first _).trans
      (mul_le_mul_of_nonneg_left (affine_bracket w v hr) hl)) hr.le
    unfold affineLogBound
    linarith only [hh,mul_nonneg (by positivity : 0 ≤ r^2*L*(affineFactor w r)^2)
      (bracket_pos v).le]
  rw [(affine_log hf hr w v).fderiv,(affine_log hf hr w z).fderiv,
    ← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
  have hh := hf.logControl.variation _ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hs) hR) _ (affine_energy w hr hv) _ (affine_energy w hr hz)
  rw [affine_sub w v z hr] at hh
  have hq := one_pos.trans_le hR
  unfold affineLogBound
  linarith only [mul_le_mul_of_nonneg_left hh hr.le,
    show 0 ≤ r*L*affineFactor w r*R*‖v-z‖ by positivity]

theorem affine_slice (hf : LogSlice f c C a A L) (hr : 0 < r) (w : Velocity) :
    LogSlice (rescale w r f) (r^3*(c*exp (-2*A*‖w‖^2))) (r^3*(C*exp (a*‖w‖^2)))
      (a/2*r^2) (2*A*r^2) (affineLogBound w r L) :=
  ⟨rescale_density hr hf.density w,affine_gaussians hf.bounds hr w,affine_control hf hr w⟩

end LongTime

end FengWangKac.Boltzmann
