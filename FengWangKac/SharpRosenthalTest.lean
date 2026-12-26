import FengWangKac.SharpRosenthalProduct

/-!
# Bounded measurable tests on probability spaces
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}

structure Test (f : α → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ x, |f x| ≤ C

namespace Test

theorem integ (h : Test f) (μ : Measure α) [IsProbabilityMeasure μ] :
    Integrable f μ := by
  obtain ⟨C,hC⟩ := h.bound
  exact (integrable_const C).mono' h.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)

theorem comp (h : Test f) {g : β → α} (hg : Measurable g) : Test (fun x => f (g x)) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.meas.comp hg,C,fun x => hC _⟩

theorem const (c : ℝ) : Test (fun _ : α => c) :=
  ⟨measurable_const,|c|,fun _ => le_rfl⟩

theorem add (h : Test f) (k : Test g) : Test (fun x => f x + g x) := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨D,hD⟩ := k.bound
  exact ⟨h.meas.add k.meas,C+D,fun x =>
    (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem mul (h : Test f) (k : Test g) : Test (fun x => f x * g x) := by
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨D,hD⟩ := k.bound
  exact ⟨h.meas.mul k.meas,C*D,fun x => by
    rw [abs_mul]
    exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))⟩

theorem sub (h : Test f) (k : Test g) : Test (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((const (-1)).mul k)

theorem pow (h : Test f) (r : ℕ) : Test (fun x => f x ^ r) := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨h.meas.pow_const _,C^r,fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) _⟩

theorem sum {ι : Type*} (s : Finset ι) {u : ι → α → ℝ} (h : ∀ i, Test (u i)) :
    Test (fun x => ∑ i ∈ s, u i x) := by
  choose C hC using fun i => (h i).bound
  exact ⟨Finset.measurable_fun_sum _ fun i _ => (h i).meas,∑ i ∈ s, C i,fun x =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hC i x)⟩

theorem int {u : β × α → ℝ} (h : Test u) (μ : Measure α) [IsProbabilityMeasure μ] :
    Test (fun x => ∫ y, u (x,y) ∂μ) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable,C,fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (by
    filter_upwards with y
    simpa only [Real.norm_eq_abs] using hC (x,y)) |>.trans_eq (by simp)

end Test
end FengWangKac.Sharp.Rosenthal
