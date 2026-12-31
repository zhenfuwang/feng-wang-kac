import FengWangKac.BoltzmannHSEmCap

/-! # Localizing the wide score error while keeping the inverse-cubic term in the small ball -/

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


namespace Two

theorem rest_meas (hf : LogSlice f c C a A L) (S : Shell) (v₀ : Velocity) (δ : ℝ) :
    Measurable (twoRest f S v₀ δ) := by
  have h₁ := (logGradient_cont hf).comp (at_cont S).fst
  have h₂ := (logGradient_cont hf).comp (at_cont S).snd
  have hr : Continuous (twoRaw f S δ) := (likelihood_cont hf _).mul
    ((continuous_const.mul (h₁.norm.pow 2)).add (h₂.norm.pow 2))
  have hw : Measurable (twoWide f S v₀ δ) :=
    hr.measurable.indicator ((at_cont S).fst.measurable measurableSet_closedBall)
  have hs : Measurable (twoSmall f S v₀ δ) :=
    ((likelihood_cont hf S).measurable.mul measurable_const).indicator
      ((at_cont S).fst.measurable measurableSet_closedBall)
  exact (hw.add hs).add ((likelihood_cont hf S).measurable.mul measurable_const)

theorem local_charge (hf : PositiveDensity f)
    (hd : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ))
    (h : e ∈ HSL.cap d δ) :
    charge f S (parallel f (atDirection S d)) v₀ δ e ≤
      4 * sectionAt (Center.cost f) S (e,d) + twoRest f S v₀ δ e := by
  have hc : d ∈ HSL.cap e δ := by
    change ‖(d:Velocity)-(e:Velocity)‖ ≤ δ
    rw [norm_sub_rev]
    exact h
  have he : (atDirection S e).1 ∈ closedBall v₀ ((1+(S.2:ℝ))*δ) :=
    mem_closedBall.mpr ((cap_transfer S hc v₀ hd).trans_eq (by ring))
  rw [twoRest,twoWide,indicator_of_mem (show e ∈ {e | (atDirection S e).1 ∈
    closedBall v₀ ((1+(S.2:ℝ))*δ)} from he)]
  simp only [twoRaw,charge,payment,likelihood,variance,sectionAt,Center.cost,
    eventOf,before,after,outgoing_atDirection]
  have hh := mul_nonneg (product_pos hf (atDirection S d)).le
    (sq_nonneg ‖parallel f (atDirection S e) - parallel f (atDirection S d)‖)
  unfold parallel at hh ⊢
  linarith only [hh]

theorem vanish
    (hd : (atDirection S d).1 ∉ closedBall v₀ ((1+(S.2:ℝ)/2)*δ))
    (hδ : 0 < δ) (hu : δ ≤ 1) (h : e ∈ HSL.cap d (δ/2)) :
    target f S v₀ (δ^2) e = 0 := by
  apply indicator_of_notMem
  intro he
  have hr : 0 < (S.2:ℝ) := S.2.property
  exact hd (mem_closedBall.mpr ((cap_transfer S h v₀ he).trans
    (by linarith only [mul_pos hr hδ,mul_le_mul_of_nonneg_left hu hδ.le])))

end Two
end Fisher.LocalCap
end FengWangKac.Boltzmann
