import FengWangKac.BoltzmannHSLzKernel

/-! # Transfer cap estimates to a ball of pre-collisional velocities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem target_meas (hf : LogSlice f c C a A L) (S : Shell) (v₀ : Velocity) (δ : ℝ) :
    Measurable (target f S v₀ δ) :=
  (rawTarget_cont hf S).measurable.indicator ((at_cont S).fst.measurable measurableSet_closedBall)

theorem rest_meas (hf : LogSlice f c C a A L) (S : Shell) (v₀ : Velocity) (δ : ℝ) :
    Measurable (rest f S v₀ δ) := by
  have h₁ := (logGradient_cont hf).comp (at_cont S).fst
  have h₂ := (logGradient_cont hf).comp (at_cont S).snd
  have hh : Continuous (rawRest f S δ) := (likelihood_cont hf _).mul
    (((continuous_const.mul (h₁.norm.pow 2)).add (h₂.norm.pow 2)).add continuous_const)
  exact hh.measurable.indicator ((at_cont S).fst.measurable measurableSet_closedBall)

theorem center_meas (hf : LogSlice f c C a A L) (S : Shell) :
    Measurable (sectionAt (Center.cost f) S) :=
  (Center.measurable_cost hf).comp
    (((at_cont S).measurable.comp measurable_fst).prodMk measurable_snd)

theorem cost_nonneg (hf : PositiveDensity f) (S : Shell) (Z : Velocity) (δ : ℝ)
    (e : Direction) : 0 ≤ cost f S Z δ e := by
  apply mul_nonneg (product_pos hf _).le
  positivity

theorem pre_distance (S : Shell) (e d : Direction) :
    dist (atDirection S e).1 (atDirection S d).1 =
      (S.2:ℝ)/2 * ‖(e:Velocity)-(d:Velocity)‖ := by
  have hr : 0 < (S.2:ℝ) := S.2.property
  rw [at_pair,at_pair]
  simp only [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg
    (by positivity : 0 ≤ (S.2:ℝ)/2)]

theorem cap_transfer (S : Shell) (h : e ∈ HSL.cap d δ) (v₀ : Velocity)
    (he : (atDirection S e).1 ∈ closedBall v₀ R) :
    dist (atDirection S d).1 v₀ ≤ (S.2:ℝ)/2 * δ + R := by
  refine (dist_triangle _ (atDirection S e).1 _).trans (add_le_add ?_ (mem_closedBall.mp he))
  rw [dist_comm,pre_distance]
  exact mul_le_mul_of_nonneg_left h (half_pos (show 0 < (S.2:ℝ) from S.2.property)).le

theorem cost_local (hf : PositiveDensity f)
    (hd : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ))
    (h : e ∈ HSL.cap d δ) :
    cost f S (parallel f (atDirection S d)) δ e ≤
      4 * sectionAt (Center.cost f) S (e,d) + rest f S v₀ δ e := by
  have hc : d ∈ HSL.cap e δ := by
    change ‖(d:Velocity)-(e:Velocity)‖ ≤ δ
    rw [norm_sub_rev]
    exact h
  have he : (atDirection S e).1 ∈ closedBall v₀ ((1+(S.2:ℝ))*δ) :=
    mem_closedBall.mpr ((cap_transfer S hc v₀ hd).trans_eq (by ring))
  rw [rest,indicator_of_mem (show e ∈ {e | (atDirection S e).1 ∈
    closedBall v₀ ((1+(S.2:ℝ))*δ)} from he)]
  simp only [rawRest,cost,sectionAt,Center.cost,eventOf,before,after,outgoing_atDirection]
  linarith only [mul_nonneg (product_pos hf (atDirection S d)).le
    (sq_nonneg ‖parallel f (atDirection S e) - parallel f (atDirection S d)‖)]

theorem target_vanish
    (hd : (atDirection S d).1 ∉ closedBall v₀ ((1+(S.2:ℝ)/2)*δ))
    (hδ : 0 < δ) (h : e ∈ HSL.cap d (δ/2)) : target f S v₀ δ e = 0 := by
  apply indicator_of_notMem
  intro he
  have hr : 0 < (S.2:ℝ) := S.2.property
  exact hd (mem_closedBall.mpr ((cap_transfer S h v₀ he).trans
    (by linarith only [mul_pos hr hδ])))

end Fisher.LocalCap
end FengWangKac.Boltzmann
