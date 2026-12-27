import FengWangKac.BoltzmannJumpTest
import FengWangKac.BoltzmannJumpEntropy

/-! # A logarithmic comparison at a jump, with an explicit holding term -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Jump

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {J : Jump μ} {F P B G U E A : α → ℝ} {L K a b c r s t : ℝ}

def score (F P B : α → ℝ) (x : α) := log (F x / P x) - B x

def gainRatioIntegral (J : Jump μ) (P : α → ℝ) (x : α) :=
  ∫ σ, J.rate (x,σ) * (P (J.target (x,σ)) / P x) ∂surface

/-- A clock represents the gain plus a holding term. A is the ratio of the
updated reference density to its input. -/
structure Update (J : Jump μ) (L : ℝ) (P A : α → ℝ) : Prop where
  bounded : J.Bounded L
  pos : ∀ x, 0 < P x
  measurable : Measurable P
  finite : ∀ x, Integrable (fun σ => J.rate (x,σ) * (P (J.target (x,σ)) / P x)) surface
  identity : ∀ x, J.gainRatioIntegral P x = L * A x - (L - J.frequency x)

omit [MeasurableSpace α] in
theorem tangent {x y : α} (hx : 0 ≤ F x) (hy : 0 ≤ F y) (hs : 0 < F x → 0 < F y)
    (hp : ∀ z, 0 < P z) (hg : 0 < G y)
    (he : B x - B y ≤ E x + log (G y)) :
    F x * (score F P B y - score F P B x) ≤
      F y * G y * (P x / P y) + F x * (E x - 1) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,add_zero]
    exact mul_nonneg (mul_nonneg hy hg.le) (div_pos (hp _) (hp _)).le
  have hf := hs h
  have hu := hp x
  have hv := hp y
  have ht := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos
    (show 0 < (F y * G y * (P x / P y)) / F x by positivity)) h.le
  rw [log_div (by positivity) h.ne',log_mul (by positivity) (by positivity),
    log_mul hf.ne' hg.ne',log_div hu.ne' hv.ne',sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at ht
  rw [score,score,log_div hf.ne' hv.ne',log_div h.ne' hu.ne']
  linarith only [ht,mul_le_mul_of_nonneg_left he h.le]

theorem hold_nonneg (hg : 0 < a) (he : 0 ≤ b + log a) : 0 ≤ a + (b - 1) := by
  linarith only [he,log_le_sub_one_of_pos hg]

theorem Update.collapse (h : J.Update L P A) (x : α) (hx : 0 ≤ F x)
    (hg : 0 < G x) (he : 0 ≤ E x + log (G x)) :
    F x * G x * J.gainRatioIntegral P x + J.frequency x * (F x * (E x - 1)) ≤
    L * (F x * (G x * A x) + F x * (E x - 1)) := by
  have hh := mul_nonneg (sub_nonneg.mpr (h.bounded.bound x))
    (mul_nonneg hx (hold_nonneg hg he))
  rw [h.identity x]
  linarith only [hh]

end Jump

end FengWangKac.Boltzmann
