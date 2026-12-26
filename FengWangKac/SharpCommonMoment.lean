import FengWangKac.SharpCommonCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite moment bounds with an explicit density

Products are controlled by moments of doubled order. Constants are
independent of the parameter indexing the density.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Common

variable {E : Type} [MeasureSpace E] {u v W : E → ℝ} {A B r : ℝ}

structure Moment (W u : E → ℝ) (r A : ℝ) : Prop where
  meas : Measurable u
  int : Integrable (fun x => |u x|^r * W x)
  bound : (∫ x, |u x|^r * W x) ≤ A

theorem moment_of_le (hu : Measurable u) (hm : Measurable W) (hw : ∀ x, 0 ≤ W x)
    (hi : Integrable v) (hb : (∫ x, v x) ≤ A) (h : ∀ x, |u x|^r * W x ≤ v x) :
    Moment W u r A := by
  have h₁ : Integrable (fun x => |u x|^r * W x) := by
    refine hi.mono' (((continuous_abs.measurable.comp hu).pow_const r).mul hm).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hw x))]
    exact h x
  exact ⟨hu,h₁,(integral_mono h₁ hi h).trans hb⟩

theorem pair_power {x y z : ℝ} (hr : 0 < r) (hz : |z| ≤ |x| + |y|) :
    |z|^r ≤ 2^r * (|x|^r + |y|^r) := by
  have hu : |z| ≤ 2 * max |x| |y| := by
    rw [two_mul]
    exact hz.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (Real.rpow_le_rpow (abs_nonneg z) hu hr.le).trans ?_
  rw [Real.mul_rpow zero_le_two (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |x| |y| with hx|hx
  · rw [max_eq_right hx]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left hx]
  exact le_add_of_nonneg_right (by positivity)

theorem Moment.combine (h : Moment W u r A) (k : Moment W v r B)
    (hm : Measurable W) (hw : ∀ x, 0 ≤ W x) (hr : 0 < r)
    {z : E → ℝ} (hz : Measurable z) (hle : ∀ x, |z x| ≤ |u x| + |v x|) :
    Moment W z r (2^r * (A+B)) := by
  refine moment_of_le hz hm hw ((h.int.add k.int).const_mul (2^r)) ?_ ?_
  · rw [integral_const_mul,integral_add' h.int k.int]
    exact mul_le_mul_of_nonneg_left (add_le_add h.bound k.bound) (by positivity)
  intro x
  exact (mul_le_mul_of_nonneg_right (pair_power hr (hle x)) (hw x)).trans_eq
    (by simp only [Pi.add_apply,add_mul,mul_add,mul_assoc])

theorem Moment.product (h : Moment W u (r*2) A) (k : Moment W v (r*2) B)
    (hm : Measurable W) (hw : ∀ x, 0 ≤ W x) :
    Moment W (fun x => u x * v x) r (A+B) := by
  refine moment_of_le (h.meas.mul k.meas) hm hw (h.int.add k.int)
    ((integral_add' h.int k.int).trans_le (add_le_add h.bound k.bound)) ?_
  intro x
  rw [Pi.add_apply,← add_mul,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    Real.rpow_mul (abs_nonneg _),Real.rpow_mul (abs_nonneg _),Real.rpow_two,Real.rpow_two]
  apply mul_le_mul_of_nonneg_right _ (hw x)
  nlinarith only [sq_nonneg (|u x|^r - |v x|^r),sq_nonneg (|u x|^r),sq_nonneg (|v x|^r)]

theorem Moment.smaller (h : Moment W u r A) (hm : Measurable W) (hw : ∀ x, 0 ≤ W x)
    (hr : 0 < r) (hv : Measurable v) (hle : ∀ x, |v x| ≤ |u x|) : Moment W v r A :=
  moment_of_le hv hm hw h.int h.bound fun x =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hle x) hr.le) (hw x)

end FengWangKac.Sharp.Common
