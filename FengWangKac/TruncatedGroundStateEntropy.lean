import FengWangKac.GroundStateBasic
import FengWangKac.PreliminaryMoment

/-!
# A weighted entropy bound using only an upper bound on the density

The large-ratio part of relative entropy needs only an upper bound on
the logarithm. The Maxwellian supplies the quadratic weight. The only
tail assumption here is a finite second moment.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.TruncatedGroundState
open GroundState

variable {f g : Velocity → ℝ} {K : ℝ} {k : ℕ}

theorem second_moment (h : PositiveDensity f) (hk : 2 ≤ k)
    (hi : Integrable (fun v => bracket v ^ k * f v)) :
    Integrable (fun v => bracket v ^ 2 * f v) := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  refine hi.mono' ((hc.pow 2).aestronglyMeasurable.mul h.integrable.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h.pos v).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) hk) (h.pos v).le

theorem weighted_integrable (h : Integrable (fun v => bracket v ^ 2 * f v))
    (hc : Continuous g) (hp : ∀ v, 0 ≤ g v)
    (hb : ∀ v, g v ^ 2 * maxwellian v ≤ f v) :
    Integrable (fun v => bracket v ^ 2 * deviation g v) := by
  have hm : Continuous bracket := by unfold bracket; fun_prop
  have hd : Continuous (deviation g) :=
    ((hc.sub continuous_const).pow 2).mul maxwellian_smooth.continuous
  refine (h.add'' (integrable_maxwellian_moment 2)).mono'
    ((hm.pow 2).mul hd).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (deviation_nonneg _ _)), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold deviation
  nlinarith only [hb v, mul_nonneg (hp v) (maxwellian_pos v).le]

private theorem comparison {z B X : ℝ} (hz : 0 < z) (hB : 0 ≤ B) (hX : 1 ≤ X)
    (hb : log (z ^ 2) ≤ B * X) :
    z ^ 2 * log (z ^ 2) - z ^ 2 + 1 ≤ (5 + 4 * B) * X * (z - 1) ^ 2 := by
  have hx := zero_lt_one.trans_le hX
  rcases le_total z 2 with hz' | hz'
  · have he : log (z ^ 2) ≤ 2 * (z - 1) := by
      rw [log_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz) zero_le_two
    calc
      _ ≤ z ^ 2 * (2 * (z - 1)) - z ^ 2 + 1 := by gcongr
      _ = (2 * z + 1) * (z - 1) ^ 2 := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          ((show 2 * z + 1 ≤ 5 + 4 * B by linarith).trans
            (le_mul_of_one_le_right (by positivity) hX)) (sq_nonneg _)
  · have hs : 1 ≤ z ^ 2 := by nlinarith
    calc
      _ ≤ z ^ 2 * (B * X) := by
        linarith only [hs, mul_le_mul_of_nonneg_left hb (sq_nonneg z)]
      _ ≤ 4 * (z - 1) ^ 2 * (B * X) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hz']) (by positivity)
      _ = 4 * B * X * (z - 1) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

def logBound (K : ℝ) := 1 + K + |log maxwellianScale|

private theorem log_bound (hK : 0 < K) (h : PositiveDensity f)
    (hu : ∀ v, f v ≤ K) (v : Velocity) :
    log (f v / maxwellian v) ≤ logBound K * bracket v ^ 2 := by
  rw [log_div (h.pos v).ne' (maxwellian_pos v).ne', maxwellian,
    log_mul (inv_ne_zero maxwellianScale_pos.ne') (exp_pos _).ne', log_inv, log_exp,
    logBound, bracket_sq]
  have hh : log (f v) ≤ K - 1 := by linarith only [log_le_sub_one_of_pos (h.pos v), hu v]
  have hm := mul_nonneg (show 0 ≤ K + |log maxwellianScale| by positivity) (sq_nonneg ‖v‖)
  linarith only [hh, hm, le_abs_self (log maxwellianScale), sq_nonneg ‖v‖]

def entropyCost (K : ℝ) := 5 + 4 * logBound K

theorem entropyCost_pos (hK : 0 < K) : 0 < entropyCost K := by
  unfold entropyCost logBound
  positivity

theorem entropy_pointwise (hK : 0 < K) (h : PositiveDensity f)
    (hu : ∀ v, f v ≤ K) (v : Velocity) :
    f v * log (f v / maxwellian v) - f v + maxwellian v ≤
      entropyCost K * (bracket v ^ 2 * deviation (groundState f) v) := by
  have hs : groundState f v ^ 2 = f v / maxwellian v :=
    Real.sq_sqrt (div_pos (h.pos v) (maxwellian_pos v)).le
  have hi := comparison (pos h.pos v) (show 0 ≤ logBound K by unfold logBound; positivity)
    (one_le_pow₀ (bracket_ge_one v) (n := 2)) (by rw [hs]; exact log_bound hK h hu v)
  have hh := mul_le_mul_of_nonneg_right hi (maxwellian_pos v).le
  rw [add_mul, sub_mul, one_mul, mul_right_comm (groundState f v ^ 2), square h.pos, hs] at hh
  exact hh.trans_eq (by unfold entropyCost deviation; ring)

private theorem relative_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * log (a / b) - a + b := by
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [log_div hb.ne' ha.ne', sub_mul (b / a), div_mul_cancel₀ _ ha.ne'] at h
  rw [log_div ha.ne' hb.ne']
  linarith only [h]

/-- Integrability and a weighted squared-distance bound with cost
independent of any Gaussian profile of the density. -/
theorem entropy_le_weighted (hK : 0 < K) (h : PositiveDensity f) (hc : ContDiff ℝ 1 f)
    (hu : ∀ v, f v ≤ K) (hi : Integrable (fun v => bracket v ^ 2 * f v)) :
    Integrable (fun v => f v * log (f v / maxwellian v)) ∧
      velocityEntropy f maxwellian ≤ entropyCost K *
        ∫ v, bracket v ^ 2 * deviation (groundState f) v := by
  have hw := (weighted_integrable hi (smooth hc h.pos).continuous (fun x => (pos h.pos x).le)
    (fun x => (square h.pos x).le)).const_mul (entropyCost K)
  have ht := hc.continuous.div maxwellian_smooth.continuous (fun v => (maxwellian_pos v).ne')
  have hh : Continuous (fun v => f v * log (f v / maxwellian v)) :=
    hc.continuous.mul (ht.log (fun v => (div_pos (h.pos v) (maxwellian_pos v)).ne'))
  have hp := entropy_pointwise hK h hu
  have he : Integrable (fun v => f v * log (f v / maxwellian v) - f v + maxwellian v) := by
    refine hw.mono' ((hh.sub hc.continuous).add maxwellian_smooth.continuous).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (relative_nonneg (h.pos v) (maxwellian_pos v))]
    exact hp v
  have hj : Integrable (fun v => f v * log (f v / maxwellian v)) := by
    refine ((he.sub' maxwellian_integrable).add'' h.integrable).congr ?_
    filter_upwards with v
    simp only [add_sub_cancel_right, sub_add_cancel]
  have hs := integral_mono he hw hp
  rw [integral_add (hj.sub' h.integrable) maxwellian_integrable, integral_sub hj h.integrable,
    integral_const_mul, h.mass, integral_maxwellian, sub_add_cancel] at hs
  exact ⟨hj, hs⟩

end FengWangKac.TruncatedGroundState
