import FengWangKac.SharpLocalLog
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# A common fourth-power budget for the pair estimate

Both conjugate moments fit in a single number A ≥ 1. Its fourth power
is bounded by a constant times one plus the original likelihood norm.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {r : α → ℝ} {p u A : ℝ}

structure Likelihood (μ : Measure α) (r : α → ℝ) (u A : ℝ) : Prop where
  nonneg : 0 ≤ᵐ[μ] r
  integrable : Integrable r μ
  mass : (∫ x, r x ∂μ) = 1
  one : 1 ≤ A
  plain_int : Integrable (fun x => r x ^ u) μ
  log_int : Integrable (fun x => logCost (r x) ^ u) μ
  plain : (∫ x, r x ^ u ∂μ) ≤ A
  weighted : (∫ x, logCost (r x) ^ u ∂μ) ≤ A

def intermediatePower (p : ℝ) := 1 + (p - 1) * (4 * p)⁻¹

def momentFactor (p u : ℝ) := 2 + logFactor (intermediatePower p) u

theorem likelihood_budget [IsProbabilityMeasure μ]
    (hr : 0 ≤ᵐ[μ] r) (hi : Integrable r μ) (hm : (∫ x, r x ∂μ) = 1)
    (hp : 1 < p) (hu : 1 < u) (hs : u < intermediatePower p)
    (hq : Integrable (fun x => r x ^ p) μ) :
    ∃ A, Likelihood μ r u A ∧
      A ^ 4 ≤ momentFactor p u ^ 4 * (1 + (∫ x, r x ^ p ∂μ) ^ p⁻¹) := by
  let t := (4 * p)⁻¹
  let Z := 1 + ∫ x, r x ^ p ∂μ
  have hp' := zero_lt_one.trans hp
  have hu' := zero_lt_one.trans hu
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hm₀ : 0 ≤ ∫ x, r x ^ p ∂μ :=
    integral_nonneg_of_ae (hr.mono fun _ hx => Real.rpow_nonneg hx _)
  have hz : 1 ≤ Z := le_add_of_nonneg_right hm₀
  have hz' := zero_lt_one.trans_le hz
  have h₁ := Real.one_le_rpow hz ht.le
  have hl : 0 ≤ logFactor (intermediatePower p) u := by
    unfold logFactor
    exact Real.rpow_nonneg (inv_nonneg.mpr (div_nonneg (sub_nonneg.mpr hs.le) hu'.le)) _
  obtain ⟨hσ,hv⟩ := interpolate_likelihood hr hi hm hp ht ht' hq
  change (∫ x, r x ^ intermediatePower p ∂μ) ≤ Z ^ t at hv
  obtain ⟨h₀,hlog,hplain,hweighted⟩ := likelihood_costs hr hi hu hs hσ
  refine ⟨momentFactor p u * Z ^ t,⟨hr,hi,hm,?_,h₀,hlog,?_,?_⟩,?_⟩
  · unfold momentFactor
    nlinarith
  · unfold momentFactor
    linarith only [hplain,hv,h₁,mul_nonneg hl (zero_le_one.trans h₁)]
  · unfold momentFactor
    linarith only [hweighted,mul_le_mul_of_nonneg_left hv hl,h₁]
  · rw [mul_pow,← Real.rpow_mul_natCast hz'.le, show t * (↑(4:ℕ) : ℝ) = p⁻¹ by
      unfold t; push_cast; field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [Real.one_rpow] using Real.rpow_add_le_add_rpow zero_le_one hm₀
      (inv_nonneg.mpr hp'.le) (inv_le_one_of_one_le₀ hp.le)

end FengWangKac.Sharp
