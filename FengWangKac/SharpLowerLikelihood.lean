import FengWangKac.SharpLowerTest

/-!
# An asymmetric quadratic estimate for relative entropy

The coefficient of the moment under the particle law can be arbitrarily
small. The cost is a large but finite coefficient on the reference moment.
This is useful for singular test functions supported close to coincidence.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Pair

def likelihoodCost (a : ℝ) := 2 * (1 + exp (1 + a⁻¹))

theorem likelihoodCost_pos (a : ℝ) : 0 < likelihoodCost a := by
  unfold likelihoodCost
  positivity

theorem asymmetric {s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 < t) :
    (s-t)^2 ≤ Λ s t * (a * s + likelihoodCost a * t) := by
  have hl := lambda_pos_ref hs ht
  have hc := likelihoodCost_pos a
  by_cases he : s ≤ exp (1 + a⁻¹) * t
  · refine (lambda_quadratic hs ht).trans ?_
    rw [mul_comm _ (Λ s t)]
    apply mul_le_mul_of_nonneg_left _ hl
    unfold likelihoodCost
    linarith only [he,mul_nonneg ha.le hs]
  have he' := lt_of_not_ge he
  have he₁ : 1 ≤ exp (1 + a⁻¹) := one_le_exp (by positivity)
  have he₂ := (le_mul_of_one_le_left ht.le he₁).trans he'.le
  have hs' := ht.trans_le he₂
  have hh := (Real.log_lt_log (exp_pos _) ((lt_div_iff₀ ht).mpr he'))
  rw [Real.log_exp] at hh
  have hb : a⁻¹ * s ≤ Λ s t := by
    unfold Λ
    linarith only [mul_le_mul_of_nonneg_right hh.le hs,ht]
  have hb' := mul_le_mul_of_nonneg_left hb ha.le
  rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul] at hb'
  calc
    _ ≤ s^2 := pow_le_pow_left₀ (sub_nonneg.mpr he₂) (sub_le_self _ ht.le) _
    _ ≤ a * Λ s t * s := by rw [sq]; exact mul_le_mul_of_nonneg_right hb' hs
    _ ≤ _ := by linarith only [mul_nonneg hl (mul_nonneg hc.le ht.le)]

theorem asymmetric_test (h : EntropyPair F G) (ha : 0 < a) (hm : AEMeasurable X volume)
    (hi : Integrable (fun v => F v * X v ^ 2))
    (hj : Integrable (fun v => G v * X v ^ 2)) :
    gap F G X ^ 2 ≤ totalEntropy F G *
      (a * (∫ v, F v * X v ^ 2) + likelihoodCost a * (∫ v, G v * X v ^ 2)) := by
  obtain ⟨hu,hu'⟩ := lambda_integral h
  have ht := (h.integrable_left.aemeasurable.sub h.integrable_right.aemeasurable).mul hm
  have hb := (hi.const_mul a).add'' (hj.const_mul (likelihoodCost a))
  have hp : ∀ᵐ v ∂volume, 0 ≤ Λ (F v) (G v) ∧
      0 ≤ a * (F v * X v^2) + likelihoodCost a * (G v * X v^2) ∧
      ((F v-G v)*X v)^2 ≤ Λ (F v) (G v) *
        (a * (F v * X v^2) + likelihoodCost a * (G v * X v^2)) := by
    filter_upwards [h.nonneg,h.pos] with v hf hg
    have hc := likelihoodCost_pos a
    refine ⟨lambda_pos_ref hf hg,by positivity,?_⟩
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (asymmetric ha hf hg) (sq_nonneg _)).trans_eq (by ring)
  have he := (integral_cauchy_of_measurable hu ht hb hp).2
  rwa [hu',integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul] at he

theorem scaled_test {m : ℕ} (hn : 2 ≤ m) (h : EntropyPair F G) (ha : 0 < a)
    (hm : AEMeasurable X volume) (hi : Integrable (fun v => F v * X v ^ 2))
    (hj : Integrable (fun v => G v * X v ^ 2)) (hd : totalEntropy F G ≤ D * (2 / m)^2)
    (hb : (∫ v, F v * X v ^ 2) ≤ B) (hc : (∫ v, G v * X v ^ 2) ≤ C) :
    ((m:ℝ) * gap F G X) ^ 2 ≤ 4*D * (a * B + likelihoodCost a * C) := by
  have hn' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hh := h.totalEntropy_nonneg
  have hh' : (m:ℝ)^2 * totalEntropy F G ≤ 4*D :=
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq (by field_simp; ring)
  have h₁ := integral_nonneg_of_ae (h.nonneg.mono fun v hv => mul_nonneg hv (sq_nonneg (X v)))
  have h₂ := integral_nonneg_of_ae (h.pos.mono fun v hv => mul_nonneg hv.le (sq_nonneg (X v)))
  have hl := likelihoodCost_pos a
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (asymmetric_test h ha hm hi hj) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hh' (add_le_add (mul_le_mul_of_nonneg_left hb ha.le)
    (mul_le_mul_of_nonneg_left hc hl.le)) (by positivity)
    ((mul_nonneg (sq_nonneg _) hh).trans hh')

end FengWangKac.Sharp.Lower
