import FengWangKac.SharpGroupPrimary
import FengWangKac.SharpGhostAnchorIntegral
import FengWangKac.SharpGhostCenter

/-!
# Costs of auxiliary tests with a given budget per label
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {W : α → ℝ} {R : (Fin n → α) × β → ℝ} {a : ℝ}

theorem Budget.anchor_cost (h : Budget ((law μ n).prod ν) R (label W) C)
    {g : (Fin n → α) × β → ℝ} (hb : 0 ≤ B) (hm : Measurable g)
    (hg : ∀ X, Moment ν r (fun t => g (X,t)) (B * statistic W univ X))
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => R z^a * g z) ((law μ n).prod ν) ∧
      (∫ z, R z^a * g z ∂(law μ n).prod ν) ≤ 2 * B * (n*C) := by
  obtain ⟨hi,hj,he,hf⟩ := h.primary hb
  obtain ⟨hi',he'⟩ := anchor_integral (W := total W B) (g := g)
    (ae_of_all _ hg) hm.aemeasurable h.pos h.int hi hj ha hr har
  exact ⟨hi',he'.trans ((add_le_add hf he).trans_eq (by ring))⟩

theorem Budget.deviation_cost [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (h : Budget ((law μ n).prod ν) R (label W) C)
    {U : β → Fin n → α → E} (hb : 0 ≤ B)
    (hu : StronglyMeasurable (fun z : (Fin n → α) × β => value (U z.2) z.1))
    (hx : ∀ X, Sample ν U (fun _ x => B * W x) r X)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => R z^a * ‖deviation μ U z.1 z.2‖^2) ((law μ n).prod ν) ∧
      (∫ z, R z^a * ‖deviation μ U z.1 z.2‖^2 ∂(law μ n).prod ν) ≤
        (4 + 2*symCost r) * B * (n*C) := by
  obtain ⟨hi,hj,he,hf⟩ := h.primary hb
  rw [total_scale] at hi hj he hf
  obtain ⟨hi',he'⟩ := weighted_deviation (R := fun t X => R (X,t)) (ae_of_all _ hx)
    hu h.meas h.pos h.int h.mass hi hj ha hr har
  have hs := symCost_pos r
  exact ⟨hi',he'.trans ((add_le_add hf (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 3 + 2*symCost r))).trans_eq (by ring))⟩

end FengWangKac.Sharp.Ghost
