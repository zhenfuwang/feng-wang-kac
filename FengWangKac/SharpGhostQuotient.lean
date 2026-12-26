import FengWangKac.SharpGhostCenter
import FengWangKac.SharpGhostDual
import FengWangKac.SharpGhostCost

/-!
# The auxiliary ghost estimate with a random denominator

The moment order q may be nonintegral. The summands have a conditional
moment of integer order r at least q.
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

variable [CompleteSpace E]

theorem perspective_deviation {q : ℝ} (hq : 1 < q) (hqr : q ≤ r)
    (hX : ∀ᵐ X ∂law μ n, Sample ν U W r X)
    (hu : StronglyMeasurable (fun z : (Fin n → α) × β => value (U z.2) z.1))
    (hm : Measurable (scaleSum W)) (hp : ∀ X, 0 ≤ scaleSum W X)
    (hw : Integrable (scaleSum W) (law μ n)) :
    Integrable (fun z => (‖deviation μ U z.1 z.2‖^2)^q /
      denominator (law μ n) (scaleSum W) z.1 ^ (q-1)) ((law μ n).prod ν) ∧
    (∫ z, (‖deviation μ U z.1 z.2‖^2)^q /
      denominator (law μ n) (scaleSum W) z.1 ^ (q-1) ∂(law μ n).prod ν) ≤
      2^q * ((2 + 2*symCost r) * ∫ X, scaleSum W X ∂law μ n) := by
  have hf := (deviation_measurable (μ := μ) hu).norm.measurable.pow_const 2
  refine perspective_of_tests hq hf ((hm.comp measurable_fst).add measurable_const)
    (fun _ => sq_nonneg _) (fun _ => add_nonneg (hp _) (integral_nonneg hp)) ?_
  intro R hR hn hb
  obtain ⟨hi,hh,hs,he⟩ := bounded_scale (ν := ν) hw hR hn hb
  have ha := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le)
  have hr : 0 < r := by exact_mod_cast (zero_lt_one.trans hq).trans_le hqr
  have har : 1 - q⁻¹ + (r:ℝ)⁻¹ ≤ 1 := by
    have h := one_div_le_one_div_of_le (zero_lt_one.trans hq) hqr
    rw [one_div,one_div] at h
    linarith
  obtain ⟨hi',he'⟩ := arbitrary_mass_deviation (R := fun t X => R (X,t))
    hX hu hR (ae_of_all _ hn) hi hw hh ha hr har
  refine ⟨hi',hs,he'.trans_eq ?_⟩
  rw [he]
  ring

end FengWangKac.Sharp.Ghost
