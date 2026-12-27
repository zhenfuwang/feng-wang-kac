import FengWangKac.SharpSliceEntropy
import FengWangKac.SharpSmoothMixed

/-!
# Testing a relative entropy bound against an unbounded observable

Two applications of Cauchy–Schwarz transfer a lower bound on a
difference of expectations to L¹ distance. The second application
costs only the fourth moment under the sum of the two laws.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Pair

def gap (F G X : Configuration n → ℝ) := ∫ v, (F v - G v) * X v

theorem gap_eq (hi : Integrable (fun v => F v * X v))
    (hj : Integrable (fun v => G v * X v)) :
    gap F G X = (∫ v, F v * X v) - ∫ v, G v * X v := by
  unfold gap
  simp_rw [sub_mul]
  exact integral_sub hi hj

theorem absolute_pairing (h : EntropyPair F G) (hm : AEMeasurable X volume)
    (hi : Integrable (fun v => (F v + G v) * X v ^ 2)) :
    Integrable (fun v => |F v - G v| * |X v|) ∧
      (∫ v, |F v - G v| * |X v|) ^ 2 ≤
        2 * totalEntropy F G * (∫ v, (F v + G v) * X v ^ 2) := by
  obtain ⟨hu,hu'⟩ := lambda_integral h
  have ht : AEMeasurable (fun v => |F v - G v| * |X v|) volume :=
    by simpa only [Real.norm_eq_abs] using
      (h.integrable_left.aemeasurable.sub h.integrable_right.aemeasurable).norm.mul hm.norm
  have hp : ∀ᵐ v ∂volume, 0 ≤ 2 * Λ (F v) (G v) ∧ 0 ≤ (F v + G v) * X v^2 ∧
      (|F v - G v| * |X v|)^2 ≤ 2 * Λ (F v) (G v) * ((F v + G v) * X v^2) := by
    filter_upwards [h.nonneg,h.pos] with v hf hg
    refine ⟨mul_nonneg zero_le_two (lambda_pos_ref hf hg),by positivity,?_⟩
    rw [mul_pow,sq_abs,sq_abs]
    exact (mul_le_mul_of_nonneg_right (lambda_quadratic hf hg) (sq_nonneg _)).trans_eq (by ring)
  have he := integral_cauchy_of_measurable (hu.const_mul 2) ht hi hp
  rwa [integral_const_mul,hu'] at he

theorem test_bound (h : EntropyPair F G) (hm : AEMeasurable X volume)
    (hi : Integrable (fun v => (F v + G v) * X v ^ 2))
    (hd : totalEntropy F G ≤ D) (hb : (∫ v, (F v + G v) * X v ^ 2) ≤ B) :
    |gap F G X| ≤ √(2*D) * √B := by
  have ht := (absolute_pairing h hm hi).2
  have hz : 0 ≤ ∫ v, (F v + G v) * X v ^ 2 :=
    integral_nonneg_of_ae ((h.nonneg.and h.pos).mono fun _ hx =>
      mul_nonneg (add_nonneg hx.1 hx.2.le) (sq_nonneg _))
  have hD := h.totalEntropy_nonneg.trans hd
  refine abs_integral_le_integral_abs.trans ?_
  simp_rw [abs_mul]
  refine (le_abs_self _).trans ?_
  rw [← sqrt_sq_eq_abs,← Real.sqrt_mul (by positivity)]
  exact sqrt_le_sqrt (ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd zero_le_two)
    hb hz (by positivity)))

theorem fourth_test (h : EntropyPair F G) (hm : AEMeasurable X volume)
    (hi : Integrable (fun v => (F v + G v) * X v ^ 4))
    (hd : totalEntropy F G ≤ D) (hb : (∫ v, (F v + G v) * X v ^ 4) ≤ B) :
    gap F G X ^ 2 ≤ (∫ v, |F v - G v|) * (√(2*D) * √B) := by
  have he (v) : (X v ^ 2)^2 = X v ^ 4 := by ring
  have hi' : Integrable (fun v => (F v + G v) * (X v ^ 2)^2) := by
    simpa only [he] using hi
  obtain ⟨hc,hc'⟩ := absolute_pairing h (hm.pow_const (2:ℕ)) hi'
  have hX (v) := abs_of_nonneg (sq_nonneg (X v))
  simp only [hX,he] at hc hc'
  have hx := h.integrable_left.aemeasurable.sub h.integrable_right.aemeasurable
  have hz : ∀ᵐ v ∂volume, 0 ≤ |F v - G v| ∧ 0 ≤ |F v - G v| * X v ^ 2 ∧
      ((F v - G v)*X v)^2 ≤ |F v - G v| * (|F v - G v| * X v ^ 2) := by
    filter_upwards with v
    exact ⟨abs_nonneg _,by positivity,by rw [← mul_assoc,← sq,sq_abs,mul_pow]⟩
  have hh := (integral_cauchy_of_measurable (h.integrable_left.sub h.integrable_right).abs
    (hx.mul hm) hc hz).2
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => abs_nonneg _))
  have hD := h.totalEntropy_nonneg.trans hd
  have hy : 0 ≤ ∫ v, (F v + G v) * X v ^ 4 :=
    integral_nonneg_of_ae ((h.nonneg.and h.pos).mono fun v hx =>
      mul_nonneg (add_nonneg hx.1 hx.2.le) (by positivity))
  refine (le_abs_self _).trans ?_
  rw [← sqrt_sq_eq_abs,← Real.sqrt_mul (by positivity)]
  exact sqrt_le_sqrt (hc'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd zero_le_two)
    hb hy (by positivity)))

end FengWangKac.Sharp.Lower
