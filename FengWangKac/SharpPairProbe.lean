import FengWangKac.SharpPairBad
import FengWangKac.SharpPairAbsorb
import FengWangKac.SharpRosenthalTest

/-!
# A common class of bounded tests on ordinary labels

The class covers the clipped difference of densities and the indicators
of the high-density bands. It is closed under removing rows and columns.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

variable {h : α × α → ℝ} {L : ℝ}

def excess (a : α → ℝ) (b h : α × α → ℝ) (z : α × α) :=
  h z * (b z - a z.1 * a z.2)

structure Probe (a : α → ℝ) (b h : α × α → ℝ) (L : ℝ) : Prop where
  scale : 1 ≤ L
  meas : Measurable h
  symm : ∀ x y, h (x,y) = h (y,x)
  small : ∀ z, |h z| ≤ 1
  good : ∀ z, h z ≠ 0 → ordinary (a z.1) ∧ ordinary (a z.2)
  lower : ∀ z, L * h z ^ 2 ≤ excess a b h z
  upper : ∀ z, h z ≠ 0 → excess a b h z ≤
    240 * (row a b z + Λ (a z.2) 1)

namespace Probe

theorem test (p : Probe a b h L) : Rosenthal.Test h := ⟨p.meas,1,p.small⟩

theorem pos (p : Probe a b h L) (z : α × α) : 0 ≤ excess a b h z :=
  (mul_nonneg (zero_le_one.trans p.scale) (sq_nonneg _)).trans (p.lower z)

omit [IsProbabilityMeasure μ] in
theorem swap (p : Probe a b h L) (d : Data μ a b m A θ) (z : α × α) :
    excess a b h z.swap = excess a b h z := by
  rcases z with ⟨x,y⟩
  simp only [excess,Prod.swap_prod_mk,p.symm y x,d.symm y x,mul_comm (a y)]

omit [IsProbabilityMeasure μ] in
theorem integrable (p : Probe a b h L) (d : Data μ a b m A θ) :
    Integrable (excess a b h) (μ.prod μ) := by
  exact (d.int_b.sub (d.int_a.mul_prod d.int_a)).bdd_mul p.meas.aestronglyMeasurable
    ⟨1,fun z => by rw [Real.norm_eq_abs]; exact p.small z⟩

theorem size_nonneg (_p : Probe a b h L) (μ : Measure α) (m : ℝ) :
    0 ≤ testSize μ m h :=
  mul_nonneg (sq_nonneg m) (integral_nonneg (fun _ => sq_nonneg _))

theorem size_le (p : Probe a b h L) (d : Data μ a b m A θ) :
    L * testSize μ m h ≤ m^2 * ∫ z, excess a b h z ∂μ.prod μ := by
  unfold testSize
  rw [mul_left_comm,← integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (((p.test.pow 2).integ _).const_mul L) (p.integrable d) p.lower) (sq_nonneg m)

end Probe
end FengWangKac.Sharp.Pair
