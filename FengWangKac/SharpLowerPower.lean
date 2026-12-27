import FengWangKac.SharpSmoothMarginalPower
import FengWangKac.SharpLabelsRatio
import FengWangKac.SharpGhostAnchor
import FengWangKac.SharpGroupMoment

/-! # Transferring reference moments to particle marginals by a likelihood power -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}

theorem choose_order (hp : 1 < p) : ∃ r : ℕ, 0 < r ∧ p⁻¹ + (r:ℝ)⁻¹ ≤ 1 := by
  have hz := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  obtain ⟨r,hr⟩ := exists_nat_gt (1-p⁻¹)⁻¹
  have hr' := (inv_pos.mpr hz).trans hr
  exact ⟨r,by exact_mod_cast hr',by linarith [(inv_anti₀ (inv_pos.mpr hz) hr.le).trans_eq (inv_inv _)]⟩

theorem reference_moment (hf : PositiveDensity f) (hr : 0 < r)
    (hm : Ghost.Moment (law (hf.law : Measure Velocity) n) r X B) :
    Integrable (fun V => tensorDensity f V * X V) ∧
      (∫ V, tensorDensity f V * X V) ≤ B := by
  have he := hm.first hr
  rw [show law (hf.law : Measure Velocity) n = weighted volume (tensorDensity f) from
    (hf.tensor_law n).symm,integrable_weighted (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le),
    integral_weighted (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)] at he
  exact he

theorem transfer_moment (hf : PositiveDensity f) (h : EntropyPair F (tensorDensity f))
    (hp : 1 < p) (hr : 0 < r) (hr' : p⁻¹ + (r:ℝ)⁻¹ ≤ 1)
    (hi : Integrable (powerDensity F (tensorDensity f) p))
    (hb : (∫ V, powerDensity F (tensorDensity f) p V) ≤ M)
    (hm : Ghost.Moment (law (hf.law : Measure Velocity) n) r X B) :
    Integrable (fun V => F V * X V) ∧ (∫ V, F V * X V) ≤ (M+1)*B := by
  obtain ⟨hj,hj'⟩ := ratio_power hf hi
  obtain ⟨hn,_⟩ := ratio_properties h hf
  have hp' := zero_lt_one.trans hp
  obtain ⟨hd,he⟩ := hm.anchor (hn.mono fun V hv => Real.rpow_nonneg hv p)
    hj (inv_pos.mpr hp').le hr hr'
  have hx : (fun V => (labelRatio F f V ^ p) ^ p⁻¹ * X V)
      =ᵐ[law (hf.law : Measure Velocity) n] (fun V => labelRatio F f V * X V) := by
    filter_upwards [hn] with V hv
    rw [Real.rpow_rpow_inv hv hp'.ne']
  rw [integral_congr_ae hx,ratio_integral hf,hj'] at he
  refine ⟨?_,he.trans (mul_le_mul_of_nonneg_right (add_le_add_right hb _) hm.scale)⟩
  have hk := hd.congr hx
  rw [show law (hf.law : Measure Velocity) n = weighted volume (tensorDensity f) from
    (hf.tensor_law n).symm,integrable_weighted (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)] at hk
  simpa only [labelRatio,← mul_assoc,mul_div_cancel₀ _ (tensorDensity_pos hf.pos _).ne'] using hk

theorem sum_moment (hf : PositiveDensity f) (h : EntropyPair F (tensorDensity f))
    (hp : 1 < p) (hr : 0 < r) (hr' : p⁻¹ + (r:ℝ)⁻¹ ≤ 1)
    (hi : Integrable (powerDensity F (tensorDensity f) p))
    (hb : (∫ V, powerDensity F (tensorDensity f) p V) ≤ M)
    (hm : Ghost.Moment (law (hf.law : Measure Velocity) n) r X B) :
    Integrable (fun V => (F V + tensorDensity f V) * X V) ∧
      (∫ V, (F V + tensorDensity f V) * X V) ≤ (M+2)*B := by
  obtain ⟨hu,hu'⟩ := transfer_moment hf h hp hr hr' hi hb hm
  obtain ⟨hv,hv'⟩ := reference_moment hf hr hm
  simp_rw [add_mul (F _)]
  refine ⟨hu.add hv,?_⟩
  rw [integral_add hu hv]
  exact (add_le_add hu' hv').trans_eq (by ring)

end FengWangKac.Sharp.Lower
