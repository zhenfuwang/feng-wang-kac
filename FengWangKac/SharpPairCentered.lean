import FengWangKac.SharpPairProbe
import FengWangKac.SharpSmoothMixed

/-!
# Centering the retained test

The correction from replacing the marginal by the reference is a product
of centered first marginal densities. Its second moment only involves
ordinary labels and is bounded by the square of the one-label entropy.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

variable {h : α × α → ℝ} {L : ℝ}

private theorem correction {w D I : ℝ} (hm : 0 < m) (hD : 0 ≤ D)
    (h : m * D ≤ A) (hw : 0 ≤ w) (hi : I^2 ≤ w * (36 * (D * D))) :
    -(m^2 * I) ≤ 6 * A * √(m^2 * w) := by
  have ha := (mul_nonneg hm.le hD).trans h
  have hs := pow_le_pow_left₀ (mul_nonneg hm.le hD) h 2
  have he : (-(m^2*I))^2 ≤ (6 * A * √(m^2 * w))^2 := by
    rw [mul_pow (6*A),Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ m^4),
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m^2*w)]
  exact (le_abs_self _).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,he⟩)

def offset (a : α → ℝ) (h : α × α → ℝ) (z : α × α) :=
  h z * ((a z.1 - 1)*(a z.2 - 1))

namespace Probe

omit [IsProbabilityMeasure μ] in
theorem offset_sq (p : Probe a b h L) (d : Data μ a b m A θ) (z : α × α) :
    (offset a h z)^2 ≤ h z ^ 2 * (36 * (Λ (a z.1) 1 * Λ (a z.2) 1)) := by
  by_cases hz : h z = 0
  · simp [hz,offset]
  obtain ⟨hx,hy⟩ := p.good z hz
  simp only [offset,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hh := mul_le_mul hx.square hy.square (sq_nonneg _) (mul_nonneg (by norm_num) (d.one_nonneg _))
  linarith only [hh]

theorem offset_integral (p : Probe a b h L) (d : Data μ a b m A θ) :
    Integrable (offset a h) (μ.prod μ) ∧
      -(m^2 * ∫ z, offset a h z ∂μ.prod μ) ≤ 6 * A * √(testSize μ m h) := by
  have hm : Measurable (offset a h) := p.meas.mul
    (((d.meas_a.comp measurable_fst).sub measurable_const).mul
      ((d.meas_a.comp measurable_snd).sub measurable_const))
  have h₁ := (p.test.pow 2).integ (μ.prod μ)
  have h₂ := (d.int_one.mul_prod d.int_one).const_mul (36:ℝ)
  obtain ⟨hi,he⟩ := integral_cauchy_of_measurable h₁ hm.aemeasurable h₂
    (ae_of_all _ fun z => ⟨sq_nonneg _,mul_nonneg (by norm_num)
      (mul_nonneg (d.one_nonneg _) (d.one_nonneg _)),p.offset_sq d z⟩)
  rw [integral_const_mul,integral_prod_mul (fun x => Λ (a x) 1) (fun y => Λ (a y) 1)] at he
  exact ⟨hi,correction d.count (integral_nonneg d.one_nonneg) d.one
    (integral_nonneg (fun z => sq_nonneg (h z))) he⟩

theorem centered (p : Probe a b h L) (d : Data μ a b m A θ) {K : ℝ} (hK : 1 ≤ K)
    (hr : ∀ x, (∫ y, h (x,y)^2 ∂μ) ≤ K/m) :
    m^2 * (∫ z, excess a b h z ∂μ.prod μ) ≤
      7*A*√(testSize μ m h) + A*√K*testSize μ m h ^ θ := by
  have hc := d.corr K hK h p.meas p.symm p.small hr
  have he : (fun z => h z * (b z - a z.1 - a z.2 + 1)) = excess a b h + offset a h := by
    funext z
    simp only [Pi.add_apply,excess,offset]
    ring
  obtain ⟨hi,hb⟩ := p.offset_integral d
  rw [he,integral_add' (p.integrable d) hi] at hc
  linarith only [hc,hb]

end Probe
end FengWangKac.Sharp.Pair
