import FengWangKac.SharpSmoothEntropyIntegral

/-!
# The shifted entropy and its two derivatives

The perspective is convex jointly in the particle and reference densities.
Freezing the test at either endpoint bounds an increment on both sides.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.First

def value (x y : ℝ) := y * shiftedEntropy (x / y)

def slope (x y : ℝ) := log ((x+y)/(2*y))

def offset (x y : ℝ) := slope x y + 1 - x/y

theorem value_eq {x y : ℝ} (hy : 0 < y) :
    value x y = (x+y) * slope x y - (x-y) := by
  unfold value shiftedEntropy slope
  rw [show (1+x/y)/2 = (x+y)/(2*y) by field_simp;ring]
  field_simp
  ring

theorem value_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ value x y ∧ value x y ≤ y * entropyRemainder (x/y) ∧
      y * entropyRemainder (x/y) ≤ 25 * value x y ∧ (x-y)^2 / (x+y) ≤ 6 * value x y := by
  have hr := div_nonneg hx hy.le
  obtain ⟨hs,h₁,h₂⟩ := shiftedEntropy_bounds hr
  unfold value
  refine ⟨mul_nonneg hy.le ?_,mul_le_mul_of_nonneg_left h₂ hy.le,?_,?_⟩
  · linarith only [h₁,entropyRemainder_nonneg hr]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hy.le]
  · have ha : 0 < x+y := by positivity
    have hb : 0 < 1+x/y := by positivity
    calc
      _ = y * ((x/y-1)^2 / (1+x/y)) := by field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs hy.le]

theorem tangent {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ z) (hw : 0 < w) :
    slope x y * (z-x) + offset x y * (w-y) ≤ value z w - value x y := by
  have ht : 0 < (x+y)/(2*y) := by positivity
  have hu : 0 < (z+w)/(2*w) := by positivity
  have he := log_le_sub_one_of_pos (div_pos ht hu)
  rw [log_div ht.ne' hu.ne'] at he
  have hd := mul_le_mul_of_nonneg_left he (show 0 ≤ z+w by positivity)
  have hi : (z+w) * ((x+y)/(2*y) / ((z+w)/(2*w)) - 1) =
      w * (1 + x/y) - (z+w) := by
    have hp : 0 < z+w := by positivity
    field_simp
    ring
  rw [hi] at hd
  rw [value_eq hw,value_eq hy]
  unfold offset slope
  linarith only [hd,div_mul_cancel₀ x hy.ne']

theorem increment {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ z) (hw : 0 < w) :
    slope x y * (z-x) + offset x y * (w-y) ≤ value z w - value x y ∧
    value z w - value x y ≤ slope z w * (z-x) + offset z w * (w-y) :=
  ⟨tangent hx hy hz hw,by linarith only [tangent hz hw hx hy]⟩

end FengWangKac.Sharp.First
