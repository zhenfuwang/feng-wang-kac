import FengWangKac.SharpLocalLikelihood
import FengWangKac.SharpRosenthalBinomial

/-!
# Testing a likelihood or its logarithmic weight against a bounded statistic
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {r h : α → ℝ} {u A : ℝ} {q : ℕ}

theorem moment_memLp (hr : 0 ≤ᵐ[μ] r) (hi : Integrable r μ)
    (hu : 0 < u) (hq : Integrable (fun x => r x ^ u) μ) :
    MemLp r (ENNReal.ofReal u) μ := by
  rw [← integrable_norm_rpow_iff hi.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hu.le]
  refine hq.congr ?_
  filter_upwards [hr] with x hx
  rw [Real.norm_of_nonneg hx]

theorem moment_test [IsProbabilityMeasure μ]
    (hr : 0 ≤ᵐ[μ] r) (hi : Integrable r μ) (hA : 1 ≤ A)
    (hc : Real.HolderConjugate u q)
    (hq : Integrable (fun x => r x ^ u) μ) (ha : (∫ x, r x ^ u ∂μ) ≤ A)
    (ht : Test h) :
    (∫ x, r x * h x ∂μ) ≤ A * (∫ x, |h x| ^ q ∂μ) ^ (q:ℝ)⁻¹ := by
  have hu := (Real.holderConjugate_iff.mp hc).1
  have hu' := zero_lt_one.trans hu
  have hm := moment_memLp hr hi hu' hq
  obtain ⟨B,hB⟩ := ht.bound
  have hv : MemLp (fun x => |h x|) (ENNReal.ofReal q) μ :=
    MemLp.of_bound (by simpa only [Real.norm_eq_abs] using ht.meas.norm.aestronglyMeasurable (μ := μ)) B (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs,abs_abs] using hB x)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc hr
    (ae_of_all _ fun x => abs_nonneg (h x)) hm hv
  have ho : (∫ x, r x * h x ∂μ) ≤ ∫ x, r x * |h x| ∂μ := by
    refine le_trans (le_abs_self _) (abs_integral_le_integral_abs.trans_eq (integral_congr_ae ?_))
    filter_upwards [hr] with x hx
    rw [abs_mul,abs_of_nonneg hx]
  simp only [one_div,Real.rpow_natCast] at hh
  have hn : 0 ≤ ∫ x, |h x| ^ q ∂μ := integral_nonneg fun _ => by positivity
  refine (ho.trans hh).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hz : 0 ≤ ∫ x, r x ^ u ∂μ := integral_nonneg_of_ae
    (hr.mono fun _ hx => Real.rpow_nonneg hx _)
  exact (Real.rpow_le_rpow hz ha (by positivity)).trans
    (Real.rpow_le_self_of_one_le hA (inv_le_one_of_one_le₀ hu.le))

theorem Likelihood.log_integrable [IsProbabilityMeasure μ] (h : Likelihood μ r u A)
    (hu : 1 < u) : Integrable (fun x => logCost (r x)) μ := by
  have hm : AEMeasurable (fun x => logCost (r x)) μ :=
    h.integrable.aemeasurable.mul (aemeasurable_const.max h.integrable.aemeasurable.log)
  have hu' := zero_lt_one.trans hu
  have hl : MemLp (fun x => logCost (r x)) (ENNReal.ofReal u) μ := by
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hu').ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hu'.le]
    refine h.log_int.congr ?_
    filter_upwards [h.nonneg] with x hx
    rw [Real.norm_of_nonneg (logCost_nonneg hx)]
  exact hl.integrable (by simpa using ENNReal.ofReal_le_ofReal hu.le)

end FengWangKac.Sharp
