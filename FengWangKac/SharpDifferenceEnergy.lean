import FengWangKac.SharpDifferenceSparse

/-! # Weighted square integrals for nonnegative difference majorants -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

structure Energy (s u : Velocity → ℝ) (A : ℝ) : Prop where
  meas : Measurable u
  pos : ∀ v, 0 ≤ u v
  int : Integrable (fun v => u v^2 * s v)
  bound : (∫ v, u v^2 * s v) ≤ A

theorem Energy.mono (hu : Energy s u A) (hab : A ≤ B) : Energy s u B :=
  ⟨hu.meas,hu.pos,hu.int,hu.bound.trans hab⟩

theorem Energy.scale (hu : Energy s u A) (hC : 0 ≤ C) :
    Energy s (fun v => C * u v) (C^2*A) := by
  refine ⟨measurable_const.mul hu.meas,fun v => mul_nonneg hC (hu.pos v),?_,?_⟩
  · simp only [mul_pow,mul_assoc]
    exact hu.int.const_mul _
  simp only [mul_pow,mul_assoc,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu.bound (sq_nonneg _)

theorem Energy.add (hu : Energy s u A) (hf : Energy s f B)
    (hs : Measurable s) (hp : ∀ v, 0 ≤ s v) :
    Energy s (fun v => u v + f v) (2*(A+B)) := by
  have hi := (hu.int.add'' hf.int).const_mul (2:ℝ)
  have ht (v) : (u v + f v)^2 * s v ≤ 2 * (u v^2*s v + f v^2*s v) := by
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (u v - f v)]) (hp v)
  have hj : Integrable (fun v => (u v + f v)^2 * s v) := by
    refine hi.mono' ((((hu.meas.add hf.meas).pow_const 2).mul hs).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp v))]
    exact ht v
  refine ⟨hu.meas.add hf.meas,fun v => add_nonneg (hu.pos v) (hf.pos v),hj,
    (integral_mono hj hi ht).trans ?_⟩
  rw [integral_const_mul,integral_add hu.int hf.int]
  exact mul_le_mul_of_nonneg_left (add_le_add hu.bound hf.bound) zero_le_two

theorem constant_energy (ht : Tail s c Q) (hs : Measurable s) (hp : ∀ v, 0 ≤ s v)
    (hc : 0 < c) (ha : 0 ≤ A) : Energy s (fun _ => A) (A^2*Q) := by
  have he (v) : s v ≤ s v * exp (c*‖v‖^2) :=
    le_mul_of_one_le_right (hp v) (one_le_exp (by positivity))
  have hi : Integrable s := by
    refine ht.int.mono' hs.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (hp v)]
    exact he v
  refine ⟨measurable_const,fun _ => ha,hi.const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((integral_mono hi ht.int he).trans ht.bound) (sq_nonneg _)

end FengWangKac.Sharp.Difference
