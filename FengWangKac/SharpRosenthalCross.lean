import FengWangKac.SharpRosenthalScalar
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Bilinear estimates and centered sections of a bounded kernel
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f g : α → ℝ} {H : α × α → ℝ}

theorem square_integral (hf : Test f) (hg : Test g) (μ : Measure α) [IsProbabilityMeasure μ] :
    (∫ x, (f x + g x)^2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) + 2 * (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
  simp_rw [add_sq,mul_assoc]
  have h₁ := (hf.pow 2).integ μ
  have h₂ := ((hf.mul hg).integ μ).const_mul 2
  rw [integral_add (h₁.add'' h₂) ((hg.pow 2).integ μ),integral_add h₁ h₂,integral_const_mul]

theorem cross_le (hf : Test f) (hg : Test g) (μ : Measure α) [IsProbabilityMeasure μ] :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h : discrim (∫ x, f x ^ 2 ∂μ) (2 * ∫ x, f x * g x ∂μ) (∫ x, g x ^ 2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have hn := integral_nonneg (μ := μ) (fun x => sq_nonneg (t * f x + g x))
    rw [square_integral ((Test.const t).mul hf) hg] at hn
    simp only [mul_pow,mul_assoc,integral_const_mul] at hn
    linarith only [hn]
  rw [discrim] at h
  linarith only [h]

def rowVariance (μ : Measure α) (H : α × α → ℝ) (x : α) := ∫ y, H (x,y)^2 ∂μ

def variance (μ : Measure α) (H : α × α → ℝ) := ∫ x, rowVariance μ H x ∂μ

theorem rowVariance_test (h : Test H) (μ : Measure α) [IsProbabilityMeasure μ] :
    Test (rowVariance μ H) := (h.pow 2).int μ

theorem rowVariance_nonneg (μ : Measure α) (H : α × α → ℝ) (x : α) :
    0 ≤ rowVariance μ H x := integral_nonneg fun _ => sq_nonneg _

theorem variance_nonneg (μ : Measure α) (H : α × α → ℝ) :
    0 ≤ variance μ H := integral_nonneg (rowVariance_nonneg μ H)

theorem row (h : Test H) (x : α) : Test (fun y => H (x,y)) :=
  h.comp measurable_prodMk_left

theorem column (h : Test H) (y : α) : Test (fun x => H (x,y)) :=
  h.comp measurable_prodMk_right

def cross (μ : Measure α) (H : α × α → ℝ) (g : α → ℝ) (y : α) :=
  ∫ x, g x * H (x,y) ∂μ

theorem cross_test (h : Test H) (hg : Test g) (μ : Measure α) [IsProbabilityMeasure μ] :
    Test (cross μ H g) := by
  have h₁ : Test (fun p : α × α => g p.2 * H (p.2,p.1)) :=
    (hg.comp measurable_snd).mul (h.comp measurable_swap)
  exact h₁.int μ

theorem cross_zero (h : Test H) (hg : Test g)
    (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0) :
    (∫ y, cross μ H g y ∂μ) = 0 := by
  have h₁ : Test (fun p : α × α => g p.2 * H (p.2,p.1)) :=
    (hg.comp measurable_snd).mul (h.comp measurable_swap)
  unfold cross
  rw [integral_integral_swap (h₁.integ (μ.prod μ))]
  simp [integral_const_mul,h₀]

end FengWangKac.Sharp.Rosenthal
