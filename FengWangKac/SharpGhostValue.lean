import FengWangKac.SharpGhostAnchor
import FengWangKac.SharpGhostSample

/-!
# Integrability of sums with auxiliary moment bounds
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : β → Fin n → α → E} {W : Fin n → α → ℝ}
  {R : β → (Fin n → α) → ℝ}

omit [MeasurableSpace α] [InnerProductSpace ℝ E] in
theorem norm_value_le (u : Fin n → α → E) (X : Fin n → α) :
    ‖value u X‖ ≤ n + weight u X := by
  refine (norm_sum_le _ _).trans ?_
  have h : (∑ _ : Fin n, (1:ℝ)) = n := by simp
  rw [← h]
  unfold weight
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖u i (X i)‖-1)]

omit [InnerProductSpace ℝ E] in
theorem value_integrable (hX : ∀ᵐ X ∂law μ n, Sample ν U W r X)
    (hu : StronglyMeasurable (fun z : (Fin n → α) × β => value (U z.2) z.1))
    (hw : Integrable (scaleSum W) (law μ n)) (hr : 0 < r) :
    Integrable (fun z => value (U z.2) z.1) ((law μ n).prod ν) := by
  have he : ∀ᵐ X ∂law μ n, Integrable (fun t => value (U t) X) ν ∧
      (∫ t, ‖value (U t) X‖ ∂ν) ≤ n + scaleSum W X := by
    filter_upwards [hX] with X hx
    obtain ⟨hi,hle⟩ := (hx.cost hr).first hr
    have h₁ := (integrable_const (μ := ν) (n:ℝ)).add'' hi
    have hm : StronglyMeasurable (fun t => value (U t) X) :=
      hu.comp_measurable (measurable_const.prodMk measurable_id)
    have h₂ : Integrable (fun t => value (U t) X) ν :=
      h₁.mono' hm.aestronglyMeasurable (ae_of_all _ fun t => norm_value_le _ _)
    refine ⟨h₂,(integral_mono h₂.norm h₁ (fun t => norm_value_le _ _)).trans ?_⟩
    rw [integral_add (integrable_const _) hi,integral_const,measureReal_univ_eq_one,one_smul]
    exact add_le_add le_rfl hle
  refine (integrable_prod_iff hu.aestronglyMeasurable).mpr ⟨he.mono (fun _ h => h.1),?_⟩
  refine ((integrable_const (n:ℝ)).add'' hw).mono'
    hu.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [he] with X hx
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hx.2

end FengWangKac.Sharp.Ghost
