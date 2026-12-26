import FengWangKac.SharpGroupRows

/-!
# Reference and likelihood budgets for each label
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

structure Budget (μ : Measure α) (R : α → ℝ) (f : Fin n → α → ℝ) (C : ℝ) : Prop where
  meas : Measurable R
  pos : 0 ≤ᵐ[μ] R
  int : Integrable R μ
  mass : (∫ x, R x ∂μ) = 1
  plain_int : ∀ i, Integrable (f i) μ
  plain : ∀ i, (∫ x, f i x ∂μ) ≤ C
  change_int : ∀ i, Integrable (fun x => R x * f i x) μ
  change : ∀ i, (∫ x, R x * f i x ∂μ) ≤ C

namespace Budget

variable {R : α → ℝ} {f : Fin n → α → ℝ}

theorem pull {T : β → α} (h : Budget μ R f C)
    (ht : MeasurePreserving T ν μ) (σ : Fin m → Fin n) :
    Budget ν (fun z => R (T z)) (fun i z => f (σ i) (T z)) C := by
  have he (g : α → ℝ) (hi : Integrable g μ) :
      (∫ z, g (T z) ∂ν) = ∫ x, g x ∂μ := by
    have hm : AEStronglyMeasurable g (ν.map T) := ht.map_eq.symm ▸ hi.aestronglyMeasurable
    rw [← integral_map ht.measurable.aemeasurable hm,ht.map_eq]
  exact ⟨h.meas.comp ht.measurable,ht.quasiMeasurePreserving.ae h.pos,
    ht.integrable_comp_of_integrable h.int,(he _ h.int).trans h.mass,
    fun i => ht.integrable_comp_of_integrable (h.plain_int (σ i)),
    fun i => (he _ (h.plain_int (σ i))).trans_le (h.plain (σ i)),
    fun i => ht.integrable_comp_of_integrable (h.change_int (σ i)),
    fun i => (he _ (h.change_int (σ i))).trans_le (h.change (σ i))⟩

theorem sum_cost {g : Fin n → α → ℝ} (hi : ∀ i, Integrable (g i) μ)
    (h : ∀ i, (∫ x, g i x ∂μ) ≤ C) (hb : 0 ≤ B) :
    Integrable (fun x => B * ∑ i, g i x) μ ∧
    (∫ x, B * ∑ i, g i x ∂μ) ≤ B * (n*C) := by
  refine ⟨(integrable_finset_sum _ fun i _ => hi i).const_mul B,?_⟩
  rw [integral_const_mul,integral_finset_sum _ fun i _ => hi i]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum fun i (_ : i ∈ univ) => h i).trans_eq
      (by simp [nsmul_eq_mul])) hb

theorem sum_change (h : Budget μ R f C) (hb : 0 ≤ B) :
    Integrable (fun x => R x * (B * ∑ i, f i x)) μ ∧
    (∫ x, R x * (B * ∑ i, f i x) ∂μ) ≤ B * (n*C) := by
  have he (x) : R x * (B * ∑ i, f i x) = B * ∑ i, R x * f i x := by
    rw [mul_left_comm (R x) B,← mul_sum]
  simp_rw [he]
  exact sum_cost h.change_int h.change hb

end Budget
end FengWangKac.Sharp.Ghost
