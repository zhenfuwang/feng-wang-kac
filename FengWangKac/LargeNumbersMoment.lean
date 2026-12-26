import FengWangKac.LargeNumbersSquare
import FengWangKac.EnergyTail

/-!
# Centered observables with quadratic growth

The Gaussian moment of the energy controls a whole interval of exponential
tilts. Tensorization and the deterministic energy bound give a square
exponential moment for the sum over the other particles in Lemma 5.11.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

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

variable {a B c D M : ℝ} {X f : Velocity → ℝ}

/-- Control of the second-order remainder without any boundedness assumption. -/
private theorem centered_exp_le {x r t : ℝ} (ha : 0 < a) (ht : |t| ≤ a) (hx : 3 * a * |x| ≤ r) :
    exp (t * x) ≤ 1 + t * x + (2 * t ^ 2 / a ^ 2) * exp r := by
  have hs : a * |x| ≤ exp (a * |x|) := by linarith [add_one_le_exp (a * |x|)]
  have hs' := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, sq_abs, ← exp_nat_mul] at hs'
  have htx : |t * x| ≤ a * |x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg x)
  refine (exp_quadratic_majorant _).trans (add_le_add le_rfl ?_)
  calc
    _ = (2 * t ^ 2 / a ^ 2) * (a ^ 2 * x ^ 2 * exp |t * x|) := by field_simp
    _ ≤ (2 * t ^ 2 / a ^ 2) * (exp (↑(2 : ℕ) * (a * |x|)) * exp |t * x|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' (exp_pos _).le) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hx, htx])) (by positivity)

/-- An observable bounded by B times the energy has a finite first moment. -/
theorem integrable_quadratic_observable (ha : 0 < a) (hX : Measurable X)
    (hb : ∀ v, |X v| ≤ B * bracket v ^ 2) (hc : a * B ≤ c)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1)
    (iz : Integrable (tiltedDensity c f)) :
    Integrable (fun v => X v * f v) := by
  have iF := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  refine (iz.div_const a).mono' (hX.aestronglyMeasurable.mul iF.aestronglyMeasurable) ?_
  filter_upwards [hf] with v hv
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv, tiltedDensity, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mpr ?_) hv
  have hu := mul_le_mul_of_nonneg_left (hb v) ha.le
  linarith only [hu, mul_le_mul_of_nonneg_right hc (sq_nonneg (bracket v)),
    add_one_le_exp (c * bracket v ^ 2)]

/-- A centered observable with quadratic growth has a local sub-Gaussian bound
as soon as the reference law has one exponential energy moment. -/
theorem localMomentBound_of_centered (ha : 0 < a) (hB : 0 ≤ B)
    (hX : Measurable X) (hb : ∀ v, |X v| ≤ B * bracket v ^ 2)
    (hc : 3 * a * B ≤ c) (hD : 2 * M / a ^ 2 ≤ D ^ 2)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1)
    (hzero : (∫ v, X v * f v) = 0)
    (iz : Integrable (tiltedDensity c f)) (hz : (∫ v, tiltedDensity c f v) ≤ M) :
    LocalMomentBound volume f X a D := by
  have hc' : a * B ≤ c := by linarith [mul_nonneg ha.le hB]
  have iX := integrable_quadratic_observable ha hX hb hc' hf h1 iz
  have iF := Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero)
  intro t ht
  have haux (v : Velocity) : 3 * a * |X v| ≤ c * bracket v ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left (hb v) (by positivity : 0 ≤ 3 * a),
      mul_le_mul_of_nonneg_right hc (sq_nonneg (bracket v))]
  have iE : Integrable (fun v => exp (t * X v) * f v) := by
    refine iz.mono' ((hX.const_mul t).exp.aestronglyMeasurable.mul iF.aestronglyMeasurable) ?_
    filter_upwards [hf] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hv), tiltedDensity]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hv
    have ht' := mul_le_mul_of_nonneg_right ht (abs_nonneg (X v))
    rw [← abs_mul] at ht'
    linarith only [ht', haux v, le_abs_self (t * X v), mul_nonneg ha.le (abs_nonneg (X v))]
  refine ⟨iE, ?_⟩
  let L := 2 * t ^ 2 / a ^ 2
  have hL : 0 ≤ L := by unfold L; positivity
  have iY : Integrable (fun v => f v + t * (X v * f v)) := iF.add (iX.const_mul t)
  calc
    _ ≤ ∫ v, f v + t * (X v * f v) + L * tiltedDensity c f v := by
      refine integral_mono_ae iE (iY.add (iz.const_mul L)) ?_
      filter_upwards [hf] with v hv
      have he := mul_le_mul_of_nonneg_right (centered_exp_le ha ht (haux v)) hv
      simpa only [add_mul, one_mul, mul_assoc, L, tiltedDensity] using he
    _ = 1 + L * (∫ v, tiltedDensity c f v) := by
      rw [integral_add iY (iz.const_mul L), integral_add iF (iX.const_mul t),
        integral_const_mul, integral_const_mul, h1, hzero, mul_zero, add_zero]
    _ ≤ 1 + L * M := add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hL)
    _ ≤ _ := by
      have hh : L * M ≤ (D * t) ^ 2 := by
        rw [mul_pow]
        convert mul_le_mul_of_nonneg_right hD (sq_nonneg t) using 1
        unfold L
        ring
      linarith only [hh, add_one_le_exp ((D * t) ^ 2)]

variable {N : ℕ}

theorem tensorDensity_nonneg_ae (hf : ∀ᵐ v ∂volume, 0 ≤ f v) :
    ∀ᵐ V : Configuration N ∂volume, 0 ≤ tensorDensity f V := by
  have hpt : ∀ᵐ V : Configuration N ∂volume, ∀ i, 0 ≤ f (V i) :=
    Filter.eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => (volume : Measure Velocity))
        (i := i)).eventually hf
  exact hpt.mono fun _ hv => prod_nonneg fun i _ => hv i

/-- Tensorization leaves room for one additional particle outside the sum. -/
theorem LocalMomentBound.sum (hm : LocalMomentBound volume f X a D)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (N : ℕ) :
    LocalMomentBound volume (tensorDensity (N := N) f)
      (fun V => ∑ i, X (V i)) a (D * √(N + 1 : ℝ)) := by
  intro t ht
  obtain ⟨hi, hM⟩ := hm t ht
  have heq : (fun V : Configuration N => exp (t * (∑ j, X (V j))) * tensorDensity f V) =
      tensorDensity (fun v => exp (t * X v) * f v) := by
    funext V
    simp only [tensorDensity, mul_sum, exp_sum, prod_mul_distrib]
  rw [heq, integral_tensorDensity]
  have hp := integral_nonneg_of_ae (hf.mono fun v hv => mul_nonneg (exp_pos (t * X v)).le hv)
  refine ⟨tensorDensity_integrable hi, (pow_le_pow_left₀ hp hM N).trans ?_⟩
  rw [← exp_nat_mul, exp_le_exp, mul_right_comm D, mul_pow _ (√_), sq_sqrt (by positivity)]
  linarith only [sq_nonneg (D * t)]

end FengWangKac
