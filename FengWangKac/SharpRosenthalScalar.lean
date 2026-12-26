import FengWangKac.SharpRosenthalBinomial

/-!
# Centered scalar sums under an independent product law
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {r m : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]
  {w : ℝ} {z v f : α → ℝ}

theorem conditional_step (hr : 0 < r) (hw : 0 ≤ w)
    (hv : Test v) (hp : ∀ y, 0 ≤ v y) (hz : Test z) (h₀ : (∫ y, z y ∂μ) = 0)
    (hs : ∀ y, z y ^ 2 ≤ w * v y) :
    (∫ y, (w + 2 * z y + v y)^r ∂μ) ≤
      w^r + jump r * (w^(r-1) * (∫ y, v y ∂μ) + ∫ y, v y ^ r ∂μ) := by
  have h₁ := ((((Test.const w).add ((Test.const 2).mul hz)).add hv).pow r).integ μ
  have h₂ := (hz.integ μ).const_mul (2 * r * w^(r-1))
  have h₃ := (hv.integ μ).const_mul (w^(r-1))
  have h₄ := (hv.pow r).integ μ
  have h₅ := (integrable_const (w^r)).add'' h₂
  have h₆ := (h₃.add'' h₄).const_mul (jump r)
  refine (integral_mono h₁ (h₅.add'' h₆) fun y => taylor hr hw (hp y) (hs y)).trans_eq ?_
  rw [integral_add h₅ h₆,integral_add (integrable_const _) h₂,integral_const_mul,
    integral_const_mul,integral_add h₃ h₄,integral_const_mul,h₀]
  simp

theorem scalar (hm : 0 < m) (hr : 0 < r) (hf : Test f) (h₀ : (∫ y, f y ∂μ) = 0)
    (s : Finset (Fin m)) :
    (∫ X, (statistic f s X ^ 2)^r ∂law μ m) ≤
      momentScale r * (((m:ℝ) * ∫ y, f y ^ 2 ∂μ)^r + m * ∫ y, (f y ^ 2)^r ∂μ) := by
  have hv := hf.pow 2
  refine recursion hr hm (jump_pos r).le (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => pow_nonneg (sq_nonneg _) _)
    (fun t X => statistic f t X ^ 2) (fun t => (statistic_test hf t).pow 2)
    (fun _ _ => sq_nonneg _) (by simp [statistic]) ?_ s
  intro t i hi X
  simp_rw [statistic_insert f hi,add_sq,mul_assoc]
  exact conditional_step hr (sq_nonneg _) hv (fun _ => sq_nonneg _)
    ((Test.const (statistic f t X)).mul hf)
    (by rw [integral_const_mul,h₀,mul_zero]) (fun y => by rw [mul_pow])

end FengWangKac.Sharp.Rosenthal
