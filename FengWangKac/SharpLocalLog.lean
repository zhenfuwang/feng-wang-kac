import FengWangKac.SharpLocalInterpolation

/-!
# Log-weighted moments for the pair inequality

The power s is chosen strictly above the conjugate exponent u. Its margin
absorbs the positive part of the logarithm with a fixed constant.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {r : α → ℝ} {u s : ℝ}

def logCost (x : ℝ) := x * max 0 (log x)

def logFactor (s u : ℝ) := (((s-u)/u)⁻¹) ^ u

theorem logCost_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ logCost x :=
  mul_nonneg hx (le_max_left _ _)

theorem logCost_bound {x : ℝ} (hx : 0 ≤ x) (hu : 1 < u) (hs : u < s) :
    logCost x ^ u ≤ logFactor s u * x ^ s := by
  let a := (s-u)/u
  have hu' := zero_lt_one.trans hu
  have ha : 0 < a := div_pos (sub_pos.mpr hs) hu'
  have h : logCost x ≤ a⁻¹ * x ^ (1+a) := by
    unfold logCost
    have hh : max 0 (log x) ≤ x ^ a / a :=
      max_le (by positivity) (log_le_rpow_div hx ha)
    refine (mul_le_mul_of_nonneg_left hh hx).trans_eq ?_
    rw [rpow_add_of_nonneg hx zero_le_one ha.le,rpow_one]
    ring
  refine (rpow_le_rpow (logCost_nonneg hx) h hu'.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx,
    show (1+a)*u = s by unfold a; field_simp; ring]
  rfl

theorem likelihood_costs [IsProbabilityMeasure μ]
    (hr : 0 ≤ᵐ[μ] r) (hi : Integrable r μ) (hu : 1 < u) (hs : u < s)
    (hq : Integrable (fun x => r x ^ s) μ) :
    Integrable (fun x => r x ^ u) μ ∧
    Integrable (fun x => logCost (r x) ^ u) μ ∧
    (∫ x, r x ^ u ∂μ) ≤ 1 + ∫ x, r x ^ s ∂μ ∧
    (∫ x, logCost (r x) ^ u ∂μ) ≤ logFactor s u * ∫ x, r x ^ s ∂μ := by
  have h₁ : ∀ᵐ x ∂μ, r x ^ u ≤ 1 + r x ^ s := by
    filter_upwards [hr] with x hx
    rcases le_total (r x) 1 with h|h
    · exact (Real.rpow_le_one hx h (zero_lt_one.trans hu).le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
    exact (Real.rpow_le_rpow_of_exponent_le h hs.le).trans (le_add_of_nonneg_left zero_le_one)
  have h₂ : ∀ᵐ x ∂μ, logCost (r x) ^ u ≤ logFactor s u * r x ^ s :=
    hr.mono fun _ hx => logCost_bound hx hu hs
  have ia := (integrable_const (μ := μ) (1:ℝ)).add hq
  have ib := hq.const_mul (logFactor s u)
  have iu : Integrable (fun x => r x ^ u) μ := by
    refine ia.mono' (hi.aemeasurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hr,h₁] with x hx he
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  have il : Integrable (fun x => logCost (r x) ^ u) μ := by
    have hm : AEMeasurable (fun x => logCost (r x)) μ :=
      hi.aemeasurable.mul (aemeasurable_const.max hi.aemeasurable.log)
    refine ib.mono' (hm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hr,h₂] with x hx he
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (logCost_nonneg hx) _)]
  refine ⟨iu,il,(integral_mono_ae iu ia h₁).trans_eq ?_,(integral_mono_ae il ib h₂).trans_eq ?_⟩
  · rw [integral_add' (integrable_const _) hq]
    simp
  · exact integral_const_mul _ _

end FengWangKac.Sharp
