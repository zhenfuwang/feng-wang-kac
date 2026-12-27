import FengWangKac.SharpDifferenceMeanIntegral

/-! # From an unweighted local average to a square average with density -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

theorem good_average (a : Scale q N h X C) (b : Control s φ q h X C)
    (hv : Good s q X v) :
    mean (radius h X) (fun z => ‖φ z‖) v ≤ averageSize s φ q (radius h X) v := by
  let R := radius h X
  let U := fun z => ‖φ z‖^2 * s z
  have hi : IntegrableOn (fun _ : Velocity => ((2:ℝ)^q)^4 / s v) disk :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have hj := mean_int (u := U) ((b.reg.continuous.norm.pow 2).mul b.density.continuous) R v
  have hm := (mean_int b.reg.continuous.norm R v).aemeasurable
  have hp := b.pos v
  apply Real.le_sqrt_of_sq_le
  refine (integral_cauchy_of_measurable hi hm hj ?_).2.trans_eq ?_
  · filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := (0:Velocity)) (ε := 1))]
      with y hy
    have he := good_density a b hv (shift_mem a.r_pos v (by simpa using hy : ‖y‖ ≤ 1))
    have ht := b.pos (v - R • y)
    refine ⟨by positivity,mul_nonneg (sq_nonneg _) ht.le,?_⟩
    change ‖φ (v - R • y)‖^2 ≤ ((2:ℝ)^q)^4 / s v * (‖φ (v - R • y)‖^2 * s (v - R • y))
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by unfold R; ring)
  rw [setIntegral_const,smul_eq_mul]
  change volume.real disk * (((2:ℝ)^q)^4 / s v) * mean R U v =
    localCost q * mean R U v / s v
  unfold localCost diskMass
  ring

def Interpolation (q : ℕ) (D : ℝ) : Prop :=
  ∀ {φ : Velocity → Velocity} {R E : ℝ} {v w : Velocity},
    ContDiff ℝ ∞ φ → 0 < R → 0 ≤ E → (∀ i, Top (fun z => φ z i) v R E q) →
    w ∈ closedBall v R →
    ‖φ v - φ w‖ ≤ ‖v-w‖ * (D / R * (E + mean R (fun x => ‖φ x‖) v))

theorem good_difference (a : Scale q N h X C) (b : Control s φ q h X C)
    (hD : 0 < D) (hi : Interpolation q D)
    (hv : Good s q X v) (hw : w ∈ closedBall v (radius h X)) :
    ‖φ v - φ w‖ ≤ ‖v-w‖ * ((radius h X)⁻¹ *
      (D * (2*C/N^2 + averageSize s φ q (radius h X) v))) := by
  have hc := a.c_pos
  have hr := a.r_pos
  refine (hi b.reg hr (by positivity) (good_top a b hv) hw).trans ?_
  rw [← mul_assoc (radius h X)⁻¹,inv_mul_eq_div]
  gcongr
  exact good_average a b hv

end FengWangKac.Sharp.Difference
