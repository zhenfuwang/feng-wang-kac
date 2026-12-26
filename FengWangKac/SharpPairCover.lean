import FengWangKac.SharpPairProbe

/-!
# Cost of deleting a set of rows and the corresponding columns
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}

variable {h : α × α → ℝ} {L : ℝ} {U : Set α}

theorem cover (hU : MeasurableSet U) (hi : Integrable h (μ.prod μ))
    (hp : ∀ᵐ z ∂μ.prod μ, 0 ≤ h z) (hs : ∀ z, h z.swap = h z) :
    (∫ z, h z ∂μ.prod μ) ≤ (∫ z in Uᶜ ×ˢ Uᶜ, h z ∂μ.prod μ)
      + 2 * (∫ z in U ×ˢ univ, h z ∂μ.prod μ) := by
  have ht := hU.compl.prod hU.compl
  have hr : MeasurableSet (U ×ˢ (univ : Set α)) := hU.prod MeasurableSet.univ
  have hc : MeasurableSet ((univ : Set α) ×ˢ U) := MeasurableSet.univ.prod hU
  have hh := setIntegral_prod_swap (μ := μ) (ν := μ) U univ h
  simp only [hs] at hh
  refine (integral_mono_ae hi ((hi.indicator ht).add
    ((hi.indicator hr).add (hi.indicator hc))) ?_).trans_eq ?_
  · filter_upwards [hp] with z hz
    by_cases hx : z.1 ∈ U <;> by_cases hy : z.2 ∈ U <;>
      simp [Set.indicator, hx, hy, hz]
  rw [integral_add' (hi.indicator ht) ((hi.indicator hr).add (hi.indicator hc)),
    integral_add' (hi.indicator hr) (hi.indicator hc),integral_indicator ht,
    integral_indicator hr,integral_indicator hc,hh,two_mul]

namespace Probe

theorem row_cost (p : Probe a b h L) (d : Data μ a b m A θ) (hU : MeasurableSet U) :
    m^2 * (∫ z in U ×ˢ univ, excess a b h z ∂μ.prod μ) ≤
      240 * A * (2 * (m * μ.real U) + (m * μ.real U)^θ) := by
  let f : α → ℝ := fun y => Λ (a y) 1
  let S := U ×ˢ (univ : Set α)
  have h₁ : IntegrableOn (row a b) S (μ.prod μ) := d.int_row.integrableOn
  have h₂ : IntegrableOn (fun z => 1 * f z.2) S (μ.prod μ) :=
    ((integrable_const (μ := μ) (1:ℝ)).mul_prod d.int_one).integrableOn
  have hx : (∫ z in S, excess a b h z ∂μ.prod μ) ≤
      ∫ z in S, 240 * (row a b z + 1 * f z.2) ∂μ.prod μ := by
    refine setIntegral_mono_ae (p.integrable d).integrableOn
      ((h₁.add h₂).const_mul 240) ?_
    filter_upwards [d.row_nonneg] with z hz
    simp only [one_mul, f]
    by_cases he : h z = 0
    · rw [excess,he,zero_mul]
      exact mul_nonneg (by norm_num) (add_nonneg hz (d.one_nonneg _))
    exact p.upper z he
  rw [integral_const_mul,integral_add h₁ h₂,setIntegral_prod_mul (fun _ => (1:ℝ)) f,
    setIntegral_univ,setIntegral_const,smul_eq_mul,mul_one] at hx
  unfold S f at hx
  have hm := mul_le_mul_of_nonneg_left d.one (mul_nonneg d.count.le
    (measureReal_nonneg (μ := μ) (s := U)))
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg m), d.rows _ hU,hm]

end Probe
end FengWangKac.Sharp.Pair
