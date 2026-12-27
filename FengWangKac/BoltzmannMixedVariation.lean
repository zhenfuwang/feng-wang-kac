import FengWangKac.BoltzmannMotionLinear

/-! # Two first differences and the radial error in the mixed term -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}

def arcCoefficient (P : Velocity → ℝ) (L : ℝ) (v : Velocity) (x : Spin) :=
  3*|P (partner v x)| * L * |x.1|

theorem arcCoefficient_nonneg (P : Velocity → ℝ) (hL : 0 ≤ L) (v : Velocity) (x : Spin) :
    0 ≤ arcCoefficient P L v x := by unfold arcCoefficient; positivity

theorem motion_bound (hP : FactorBounds P a Λ) (hA : SupBound A L)
    (hB : SupBound B L) (v : Velocity) (s : ℝ) (x : Spin) :
    |motion P A B v s x| ≤ 2*Λ*L^2 * spinMajor a v x := by
  have he := (abs_sub (A (v+kick s x)) (A v)).trans (add_le_add (hA.bound _) (hA.bound _))
  rw [motion,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hB.bound _) (abs_nonneg _)) he
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) hA.nonneg)).trans ?_
  have hv := mul_le_mul_of_nonneg_right (factor_weight hP v x (spinWeight_one x)) (sq_nonneg L)
  linarith only [hv]

theorem mixedResidual_bound (hs : FoldAngle s) (hP : FactorBounds P a Λ) (hA : FirstBound A L)
    (hB : SupBound B L) (v : Velocity) (x : Spin) :
    |mixedResidual P A B v s x| ≤ 3*Λ*L^2 * spinMajor a v x := by
  refine (abs_sub _ _).trans ((add_le_add (motion_bound hP hA.toSupBound hB v s x)
    (motionLinear_bound hs hP hA hB v x)).trans_eq ?_)
  ring

theorem two_differences (hs : FoldAngle s) (hP : FactorBounds P a Λ)
    (hA : FirstBound A L) (hB : FirstBound B L) (v : Velocity) (x : Spin) :
    |P (partner v x) * (B (partner v x - kick s x) - B (partner v x)) *
      (A (v + kick s x) - A v)| ≤ Λ*L^2*spinMajor a v x * sin s^2 := by
  have hl := hA.nonneg
  have hb := hB.increment (partner v x-kick s x) (partner v x)
  have ha := hA.increment (v+kick s x) v
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at hb
  rw [add_sub_cancel_left] at ha
  have hd := mul_le_mul_of_nonneg_left (hs.kick_le x) hl
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hb.trans hd) (abs_nonneg _)) (ha.trans hd)
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg hl
      (mul_nonneg hs.sin_nonneg (abs_nonneg _))))).trans ?_
  have hx : |x.1|^2 ≤ spinWeight x := by rw [sq_abs,spinWeight]; linarith
  have he := mul_le_mul_of_nonneg_right (factor_weight hP v x hx)
    (show 0 ≤ L^2*sin s^2 by positivity)
  linarith only [he]

theorem motion_radial (hs : FoldAngle s) (hP : FactorBounds P a Λ)
    (hA : FirstBound A L) (hB : SupBound B L) (v : Velocity) (x : Spin) :
    |P (partner v x) * B (partner v x) * fderiv ℝ A v (kick s x - sideways s x)| ≤
      Λ*L^2*spinMajor a v x * sin s^2 := by
  have hl := hA.nonneg
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hB.bound _) (abs_nonneg _))
    ((hA.action _ _).trans (mul_le_mul_of_nonneg_left (hs.radial_bound _) hl))
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) hl)).trans ?_
  have he := mul_le_mul_of_nonneg_right (factor_weight hP v x (spinWeight_abs x))
    (show 0 ≤ L^2*sin s^2 by positivity)
  linarith only [he]

theorem mixedResidual_small (hc : Cubic h m L) (hi : I.length ≤ 2) (hs : FoldAngle s)
    (hP : FactorBounds P a Λ) (hB : FirstBound B (9*L)) (v : Velocity) (x : Spin) :
    |mixedResidual P (partialD I h) B v s x| ≤
      2*Λ*(9*L)^2 * spinMajor a v x * sin s^2 +
      arcCoefficient P (9*L) v x * arcIntegral (distanceArc h v x) s := by
  let A := partialD I h
  have hA := hc.first_bound hi
  have he : mixedResidual P A B v s x =
      P (partner v x) * (B (partner v x - kick s x) - B (partner v x)) *
        (A (v + kick s x) - A v) +
      P (partner v x) * B (partner v x) * fderiv ℝ A v (kick s x - sideways s x) +
      P (partner v x) * B (partner v x) * (A (v+kick s x)-A v-fderiv ℝ A v (kick s x)) := by
    rw [mixedResidual,motion,motionLinear,map_sub]
    ring
  change |mixedResidual P A B v s x| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    ((add_le_add (two_differences hs hP hA hB v x)
      (motion_radial hs hP hA hB.toSupBound v x)).trans_eq (by ring))) ?_)
  rw [abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hB.bound _) (abs_nonneg _))
    (hc.arc_bound hi v x hs.1.le) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hB.nonneg)).trans_eq ?_
  unfold arcCoefficient
  ring

end FengWangKac.Boltzmann
