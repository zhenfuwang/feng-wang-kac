import FengWangKac.BoltzmannHSUgLinear

/-! # Quadratic approximation and classical velocity differentiability -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
theorem Limit.error {A : Velocity →L[ℝ] ℝ} (h : Limit f v A) (hf : Shape k 2 M f)
    (hx : ‖x‖ ≤ 1) : |inc x f v - A x| ≤ 2*M * ‖x‖^2 := by
  have hh (n : ℕ) :
      |inc x f v - diff x (ratio n) f v| ≤ 2*M * ‖x‖^2 * (1-ratio n) := by
    induction n with
    | zero => simp [ratio,diff,inc]
    | succ n ih =>
      obtain ⟨hp,hp'⟩ := ratio_mem n
      have hs := hf.halve hp (mul_le_one₀ hp' (norm_nonneg x) hx) v
      rw [show ratio n.succ = ratio n/2 by unfold ratio; rw [pow_succ]; ring]
      refine (abs_sub_le _ (diff x (ratio n) f v) _).trans ((add_le_add ih hs).trans_eq ?_)
      ring
  have he := le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := inc x f v)).sub (h x)).abs
    (((tendsto_const_nhds (x := (1:ℝ))).sub ratio_tendsto).const_mul (2*M * ‖x‖^2))
    (Eventually.of_forall hh)
  simpa only [sub_zero,mul_one] using he

theorem Limit.derivative {A : Velocity →L[ℝ] ℝ} (h : Limit f v A) (hf : Shape k 2 M f) :
    HasFDerivAt f A v := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr ?_)
  intro ε hε
  have hm := hf.nonneg
  have hp : 0 < 2*M+1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:Velocity)
    (show 0 < min 1 (ε/(2*M+1)) by positivity)] with x hx
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff,lt_div_iff₀ hp] at hx
  have hi : 2*M*‖x‖ ≤ ε := by linarith [hx.2,norm_nonneg x]
  rw [Real.norm_eq_abs]
  exact (h.error hf hx.1.le).trans (by
    rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right hi (norm_nonneg _))

theorem Shape.diff (hf : Shape k 2 M f) : Differentiable ℝ f := by
  intro v
  obtain ⟨_,h⟩ := differential hf v
  exact (h.derivative hf).differentiableAt

theorem Shape.error (hf : Shape k 2 M f) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    |inc x f v - fderiv ℝ f v x| ≤ 2*M * ‖x‖^2 := by
  obtain ⟨_,h⟩ := differential hf v
  rw [(h.derivative hf).fderiv]
  exact h.error hf hx

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
