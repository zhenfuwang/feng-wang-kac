import FengWangKac.SharpRosenthalCross

/-!
# Centering both arguments of a kernel

Centering preserves symmetry and removes the mean of each row. Its
row second moments are bounded by twice the sum of the original row
second moment and the full second moment.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ}

def rowMean (μ : Measure α) (H : α × α → ℝ) (x : α) := ∫ y, H (x,y) ∂μ

def center (μ : Measure α) (H : α × α → ℝ) (z : α × α) :=
  H z - rowMean μ H z.1 - rowMean μ H z.2 + ∫ a, H a ∂μ.prod μ

theorem center_test (h : Test H) (μ : Measure α) [IsProbabilityMeasure μ] :
    Test (center μ H) :=
  ((h.sub ((h.int μ).comp measurable_fst)).sub ((h.int μ).comp measurable_snd)).add
    (Test.const _)

omit [IsProbabilityMeasure μ] in
theorem center_symm (hs : ∀ x y, H (x,y) = H (y,x)) (μ : Measure α) (x y : α) :
    center μ H (x,y) = center μ H (y,x) := by
  simp only [center,hs x y]
  ring

theorem center_zero (h : Test H) (μ : Measure α) [IsProbabilityMeasure μ] (x : α) :
    (∫ y, center μ H (x,y) ∂μ) = 0 := by
  have hr : Integrable (rowMean μ H) μ := (h.int μ).integ μ
  have hi := (row h x).integ μ
  have hc := integrable_const (μ := μ) (rowMean μ H x)
  have h₁ : Integrable (fun y => H (x,y) - rowMean μ H x) μ := hi.sub hc
  have h₂ : Integrable (fun y => H (x,y) - rowMean μ H x - rowMean μ H y) μ := h₁.sub hr
  simp only [center]
  rw [integral_add h₂ (integrable_const _),
    integral_sub h₁ hr,integral_sub hi hc,integral_prod _ (h.integ (μ.prod μ))]
  simp [rowMean]

theorem center_bound (h : Test H) (hb : ∀ z, |H z| ≤ 1)
    (μ : Measure α) [IsProbabilityMeasure μ] (z : α × α) :
    |center μ H z| ≤ 4 := by
  have hm (x) : |rowMean μ H x| ≤ 1 :=
    abs_integral_le_integral_abs.trans ((integral_mono ((row h x).integ μ).abs
      (integrable_const (1:ℝ)) (fun _ => hb _)).trans_eq (by simp))
  have hg : |∫ w, H w ∂μ.prod μ| ≤ 1 :=
    abs_integral_le_integral_abs.trans ((integral_mono (h.integ (μ.prod μ)).abs
      (integrable_const (1:ℝ)) hb).trans_eq (by simp))
  unfold center
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hg,abs_le.mp (hb z),abs_le.mp (hm z.1),abs_le.mp (hm z.2)]

theorem centered_square {f : α → ℝ} (h : Test f) (μ : Measure α) [IsProbabilityMeasure μ] :
    (∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ := by
  let a := ∫ y, f y ∂μ
  have hh := square_integral h (Test.const (-a)) μ
  rw [integral_mul_const,integral_const] at hh
  simp at hh
  simp only [sub_eq_add_neg]
  unfold a at hh
  nlinarith only [hh,sq_nonneg (∫ y, f y ∂μ)]

theorem rowMean_square (h : Test H) (μ : Measure α) [IsProbabilityMeasure μ] :
    (∫ x, rowMean μ H x ^ 2 ∂μ) ≤ variance μ H := by
  refine integral_mono (((h.int μ).pow 2).integ μ) ((rowVariance_test h μ).integ μ) ?_
  intro x
  simpa [rowVariance] using cross_le (row h x) (Test.const 1) μ

theorem center_row (h : Test H) (μ : Measure α) [IsProbabilityMeasure μ] (x : α) :
    rowVariance μ (center μ H) x ≤ 2 * (rowVariance μ H x + variance μ H) := by
  let f := fun y => H (x,y) - rowMean μ H x
  let g := fun y => rowMean μ H y - ∫ a, H a ∂μ.prod μ
  have hf : Test f := (row h x).sub (Test.const _)
  have hg : Test g := (h.int μ).sub (Test.const _)
  have hh : (∫ y, f y ^ 2 ∂μ) ≤ rowVariance μ H x := centered_square (row h x) μ
  have he : (∫ y, g y ^ 2 ∂μ) ≤ variance μ H := by
    simp only [g,integral_prod _ (h.integ (μ.prod μ))]
    exact (centered_square (h.int μ) μ).trans (rowMean_square h μ)
  have h₁ := (hf.pow 2).integ μ
  have h₂ := (hg.pow 2).integ μ
  refine (integral_mono (((row (center_test h μ) x).pow 2).integ μ)
    ((h₁.add'' h₂).const_mul 2) ?_).trans ?_
  · intro y
    dsimp only [center,f,g]
    linarith only [sq_nonneg ((H (x,y) - rowMean μ H x) +
      (rowMean μ H y - ∫ a, H a ∂μ.prod μ))]
  rw [integral_const_mul,integral_add h₁ h₂]
  exact mul_le_mul_of_nonneg_left (add_le_add hh he) zero_le_two

theorem center_variance (h : Test H) (μ : Measure α) [IsProbabilityMeasure μ] :
    variance μ (center μ H) ≤ 4 * variance μ H := by
  have hi := (rowVariance_test h μ).integ μ
  have hc := integrable_const (μ := μ) (variance μ H)
  refine (integral_mono ((rowVariance_test (center_test h μ) μ).integ μ)
    ((hi.add'' hc).const_mul 2) (center_row h μ)).trans_eq ?_
  rw [integral_const_mul,integral_add hi hc]
  simp [variance]
  ring

end FengWangKac.Sharp.Rosenthal
