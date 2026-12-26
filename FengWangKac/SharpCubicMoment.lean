import FengWangKac.LargeNumbersFlux

/-!
# Local Gaussian moments with a scale-dependent interval

The observable has cubic growth globally and a quadratic bound with
coefficient proportional to x. The first gives a uniform variance bound.
The second permits exponential tilts of size a / x.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

private theorem exp_quadratic_majorant (x : ℝ) :
    exp x ≤ 1 + x + 2 * x ^ 2 * exp |x| := by
  have he := one_le_exp (abs_nonneg x)
  by_cases hx : |x| ≤ 1
  · linarith only [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le hx), sq_nonneg x,
      mul_le_mul_of_nonneg_left he (sq_nonneg x)]
  · have hs : 1 ≤ x ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one (not_le.mp hx).le 2
    linarith only [exp_le_exp.mpr (le_abs_self x), neg_le_abs x, add_one_le_exp |x|,
      mul_le_mul_of_nonneg_right hs (exp_pos |x|).le]

variable {a B c D M x : ℝ} {X f : Velocity → ℝ}

private theorem cubic_exp (hB : 0 < B) (hc : 0 < c) {y t z : ℝ}
    (hz : |z| ≤ B*y^3) (ht : |t*z| ≤ c/2*y^2) :
    exp (t*z) ≤ 1+t*z + 2*t^2*(B^2*(6/c)^3)*exp (c*y^2) := by
  have he : y ^ 2 ≤ 6/c * exp (c/6*y^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [add_one_le_exp (c/6*y^2)]
  have h₁ := pow_le_pow_left₀ (sq_nonneg y) he 3
  rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs,mul_pow] at h₂
  have h₃ : z^2 ≤ B^2*(6/c)^3 * exp (c/2*y^2) := by
    rw [mul_assoc]
    rw [show (y^2)^3 = (y^3)^2 by ring,show 3*(c/6*y^2)=c/2*y^2 by ring] at h₁
    exact h₂.trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg B))
  refine (exp_quadratic_majorant _).trans (add_le_add le_rfl ?_)
  rw [mul_pow,← mul_assoc, mul_assoc (2*t^2),mul_assoc (2*t^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul h₃ (exp_le_exp.mpr ht) (exp_pos _).le (by positivity)).trans_eq ?_
  rw [mul_assoc,← exp_add,show c/2*y^2+c/2*y^2 = c*y^2 by ring]

theorem cubic_moment (hx : 1 ≤ x) (ha : 0 < a) (hB : 0 < B)
    (hX : Measurable X) (hb : ∀ v, |X v| ≤ B * x * bracket v ^ 2)
    (hb' : ∀ v, |X v| ≤ B * bracket v ^ 3)
    (hc : 2 * a * B ≤ c) (hD : 2 * (B^2 * (6/c)^3) * M ≤ D ^ 2)
    (e : ExponentialEnergy f c M) (hzero : (∫ v, X v * f v) = 0) :
    LocalMomentBound volume f X (a/x) D := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hc' : a/x * (B*x) ≤ c/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hx']
    linarith only [mul_le_mul_of_nonneg_right hc hx'.le]
  have hc0 := e.rate_pos
  have iX := integrable_quadratic_observable (div_pos ha hx') hX hb
    (hc'.trans (by linarith : c / 2 ≤ c)) e.nonneg e.mass e.integrable
  have iF := e.density_integrable
  intro t ht
  have haux (v : Velocity) : |t * X v| ≤ c/2 * bracket v ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul ht (hb v) (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
  have iE : Integrable (fun v => exp (t * X v) * f v) := by
    refine e.integrable.mono' ((hX.const_mul t).exp.aestronglyMeasurable.mul
      iF.aestronglyMeasurable) ?_
    filter_upwards [e.nonneg] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hv),tiltedDensity]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hv
    exact ((le_abs_self _).trans (haux v)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  refine ⟨iE, ?_⟩
  let L := 2*t^2*(B^2*(6/c)^3)
  have hL : 0 ≤ L := by unfold L; positivity
  have iY : Integrable (fun v => f v + t * (X v * f v)) := iF.add (iX.const_mul t)
  calc
    _ ≤ ∫ v, f v + t * (X v * f v) + L * tiltedDensity c f v := by
      refine integral_mono_ae iE (iY.add (e.integrable.const_mul L)) ?_
      filter_upwards [e.nonneg] with v hv
      have he := mul_le_mul_of_nonneg_right (cubic_exp hB hc0 (hb' v) (haux v)) hv
      simpa only [add_mul,one_mul,mul_assoc,L,tiltedDensity] using he
    _ = 1 + L * (∫ v, tiltedDensity c f v) := by
      rw [integral_add iY (e.integrable.const_mul L),integral_add iF (iX.const_mul t),
        integral_const_mul,integral_const_mul,e.mass,hzero,mul_zero,add_zero]
    _ ≤ 1 + L * M := add_le_add le_rfl (mul_le_mul_of_nonneg_left e.bound hL)
    _ ≤ _ := by
      unfold L
      linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg t),add_one_le_exp ((D*t)^2)]

end FengWangKac.Sharp
