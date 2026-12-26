import FengWangKac.SharpRosenthal
import FengWangKac.SharpLocalTests

/-!
# Centered pair tests under an exchangeable law

Averaging over the ordered distinct labels turns the paired test
under the changed law into an integral against the centered second
marginal relative to the original product.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
  {a : α → ℝ} {b H : α × α → ℝ} {r : (Fin m → α) → ℝ} {u A : ℝ}

theorem Rosenthal.Test.integrable_mul {f g : α → ℝ} (hf : Test f) (hg : Integrable g μ) :
    Integrable (fun x => g x * f x) μ := by
  have hi := hg.bdd_mul hf.meas.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hf.bound)
  exact hi.congr (ae_of_all _ fun x => mul_comm _ _)

variable [IsProbabilityMeasure μ]

private theorem weighted_center (ha : Integrable a μ) (hb : Integrable b (μ.prod μ))
    (h : Test H) (hs : ∀ x y, H (x,y) = H (y,x)) :
    (∫ z, H z * (b z - a z.1 - a z.2 + 1) ∂μ.prod μ) =
      (∫ z, b z * H z ∂μ.prod μ) - (∫ x, a x * rowMean μ H x ∂μ) -
        (∫ x, a x * rowMean μ H x ∂μ) + ∫ z, H z ∂μ.prod μ := by
  have h₁ : Integrable (fun z : α × α => a z.1 * H z) (μ.prod μ) :=
    h.integrable_mul (by simpa using ha.mul_prod (integrable_const (μ := μ) (1:ℝ)))
  have h₂ : Integrable (fun z : α × α => a z.2 * H z) (μ.prod μ) :=
    h.integrable_mul (by simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod ha)
  have he : (∫ z, a z.1 * H z ∂μ.prod μ) = ∫ x, a x * rowMean μ H x ∂μ := by
    rw [integral_prod _ h₁]
    simp only [integral_const_mul,rowMean]
  have he' : (∫ z, a z.2 * H z ∂μ.prod μ) = ∫ x, a x * rowMean μ H x ∂μ := by
    rw [← integral_prod_swap]
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards with z
    rcases z with ⟨x,y⟩
    simp only [Prod.swap_prod_mk,hs y x]
  have h₃ := h.integrable_mul hb
  have h₄ : Integrable (fun z => b z * H z - a z.1 * H z) (μ.prod μ) := h₃.sub h₁
  have h₅ : Integrable (fun z => b z * H z - a z.1 * H z - a z.2 * H z) (μ.prod μ) := h₄.sub h₂
  simp_rw [mul_add,mul_sub,mul_one,mul_comm (H _)]
  rw [integral_add h₅ (h.integ _),integral_sub h₄ h₂,integral_sub h₃ h₁,he,he']

theorem LabelTests.centered (hx : LabelTests μ r a b) (hr : Likelihood (law μ m) r u A)
    (h : Test H) (hs : ∀ x y, H (x,y) = H (y,x)) {i j : Fin m} (hij : i ≠ j) :
    (∫ X, r X * center μ H (X i,X j) ∂law μ m) =
      ∫ z, H z * (b z - a z.1 - a z.2 + 1) ∂μ.prod μ := by
  have h₁ : Integrable (fun X => r X * H (X i,X j)) (law μ m) :=
    (h.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).integrable_mul hr.integrable
  have h₂ (k : Fin m) : Integrable (fun X => r X * rowMean μ H (X k)) (law μ m) :=
    ((h.int μ).comp (measurable_pi_apply k)).integrable_mul hr.integrable
  have h₃ : Integrable (fun X => r X * H (X i,X j) - r X * rowMean μ H (X i)) (law μ m) :=
    h₁.sub (h₂ i)
  have h₄ : Integrable (fun X => r X * H (X i,X j) - r X * rowMean μ H (X i) -
      r X * rowMean μ H (X j)) (law μ m) := h₃.sub (h₂ j)
  rw [weighted_center hx.int_a hx.int_b h hs]
  simp only [center,mul_add,mul_sub]
  rw [integral_add h₄ (hr.integrable.mul_const _),integral_sub h₃ (h₂ j),integral_sub h₁ (h₂ i),
    integral_mul_const,hr.mass,one_mul,hx.two i j hij H h,
    hx.one i (rowMean μ H) (h.int μ),hx.one j (rowMean μ H) (h.int μ)]

end FengWangKac.Sharp
