import FengWangKac.SharpLocalProfile

/-!
# Integrable information densities and the exact entropy excess
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.TwoLabels
open Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m : ℕ} {r : (Fin m → α) → ℝ} {a : α → ℝ} {b : α × α → ℝ}

theorem pair_info (h : TwoLabels μ r a b) :
    Integrable (info a b) (μ.prod μ) ∧
    (∫ z, info a b z ∂μ.prod μ) = (∫ z, b z * log (b z) ∂μ.prod μ) -
      2 * (∫ x, a x * log (a x) ∂μ) := by
  let G (z : α × α) := b z * log (b z) - b z * log (a z.1) - b z * log (a z.2)
    - b z + a z.1 * a z.2
  have he : G =ᵐ[μ.prod μ] info a b := by
    filter_upwards [h.zeros] with z hz
    by_cases hb : b z = 0
    · simp [G,info,Λ,hb]
    have ha := mt hz hb
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp ha
    unfold G info Λ
    rw [log_div hb ha,log_mul hx hy]
    ring
  have h₁ : Integrable (fun z => b z * log (b z) - b z * log (a z.1)) (μ.prod μ) :=
    h.eb.sub h.log_first.1
  have h₂ : Integrable (fun z => b z * log (b z) - b z * log (a z.1) -
      b z * log (a z.2)) (μ.prod μ) := h₁.sub h.log_second.1
  have h₃ : Integrable (fun z => b z * log (b z) - b z * log (a z.1) -
      b z * log (a z.2) - b z) (μ.prod μ) := h₂.sub h.int_b
  have h₄ := h.int_a.mul_prod h.int_a
  have hg : Integrable G (μ.prod μ) := h₃.add h₄
  refine ⟨hg.congr he,?_⟩
  rw [← integral_congr_ae he]
  unfold G
  rw [integral_add h₃ h₄,integral_sub h₂ h.int_b,integral_sub h₁ h.log_second.1,
    integral_sub h.eb h.log_first.1,integral_prod_mul,h.mass,h.mass_pair,
    h.log_first.2,h.log_second.2]
  ring

end FengWangKac.Sharp.TwoLabels
