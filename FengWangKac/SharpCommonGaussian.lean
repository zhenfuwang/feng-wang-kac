import FengWangKac.SharpCommon
import FengWangKac.SharpSmoothMoment

/-!
# Gaussian tails of the sum of the two one-particle densities

The exponent is chosen using the conjugate of the power-moment order.
Neither the exponent nor the coefficient depends on the particle count.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {n : ℕ} {P : Configuration n → ℝ} {f g : Velocity → ℝ} {p q M l L : ℝ}

theorem young_sum (hpq : p.HolderConjugate q) {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    (x + 1) * y ≤ x^p + 2*y^q := by
  have hy' := zero_le_one.trans hy
  have hm := (Real.young_inequality_of_nonneg hx hy' hpq).trans
    (add_le_add (div_le_self (by positivity) hpq.lt.le)
      (div_le_self (by positivity) hpq.symm.lt.le))
  linarith only [hm,Real.self_le_rpow_of_one_le hy hpq.symm.lt.le]

theorem sum_gaussian (hpq : p.HolderConjugate q) (hl : 0 < l)
    (hf : GaussianProfile l L f) (hg : Integrable g) (hn : ∀ᵐ v ∂volume, 0 ≤ g v)
    (hi : Integrable (fun v => f v * (g v/f v)^p))
    (hm : (∫ v, f v * (g v/f v)^p) ≤ M) :
    Integrable (fun v => (g v + f v) * exp (l/2/q * ‖v‖^2)) ∧
    (∫ v, (g v + f v) * exp (l/2/q * ‖v‖^2)) ≤
      M + 2 * L * ∫ v : Velocity, exp (-(l/2) * ‖v‖^2) := by
  let F := fun v => f v * (g v/f v)^p
  let G := fun v : Velocity => (2 * L) * exp (-(l/2) * ‖v‖^2)
  have hG : Integrable G := (gaussian_integrable_velocity (half_pos hl)).const_mul _
  have hq := hpq.symm.pos
  have hb : ∀ᵐ v ∂volume, |(g v + f v) * exp (l/2/q * ‖v‖^2)| ≤ F v + G v := by
    filter_upwards [hn,hf.upper] with v hv hu
    have hv' := hf.pos v
    let E := exp (l/2/q * ‖v‖^2)
    have he : 1 ≤ E := Real.one_le_exp (by positivity)
    have h := mul_le_mul_of_nonneg_left (young_sum hpq (div_nonneg hv hv'.le) he) hv'.le
    rw [← mul_assoc,mul_add,mul_div_cancel₀ _ hv'.ne',mul_one,mul_add] at h
    rw [abs_of_nonneg (by positivity)]
    refine h.trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_right hu (show 0 ≤ 2 * E^q by unfold E; positivity)).trans_eq ?_
    unfold E G
    rw [← Real.exp_mul,show l/2/q * ‖v‖^2 * q = l/2 * ‖v‖^2 by field_simp,
      show -(l/2) * ‖v‖^2 = -l * ‖v‖^2 + l/2 * ‖v‖^2 by ring,Real.exp_add]
    ring
  have hu : Integrable (fun v => (g v + f v) * exp (l/2/q * ‖v‖^2)) := by
    refine (hi.add hG).mono' ((hg.add hf.integrable).aestronglyMeasurable.mul
      (show Continuous (fun v : Velocity => exp (l/2/q * ‖v‖^2)) by fun_prop).aestronglyMeasurable) ?_
    simpa only [Real.norm_eq_abs] using hb
  refine ⟨hu,(integral_mono_ae hu (hi.add hG)
    (hb.mono fun _ hv => (le_abs_self _).trans hv)).trans ?_⟩
  rw [integral_add' hi hG]
  unfold G
  rw [integral_const_mul]
  exact add_le_add hm le_rfl

theorem first_gaussian (hn : 1 ≤ n) (hp : 1 < p) (hl : 0 < l)
    (h : EntropyPair P (tensorDensity f)) (hf : GaussianProfile l L f)
    (hi : Integrable (powerDensity P (tensorDensity f) p))
    (hm : (∫ x, powerDensity P (tensorDensity f) p x) ≤ M)
    (he : g =ᵐ[volume] oneVelocity hn P) :
    Integrable (fun v => (g v + f v) * exp (l/2/conjExponent p * ‖v‖^2)) ∧
    (∫ v, (g v + f v) * exp (l/2/conjExponent p * ‖v‖^2)) ≤
      M + 2 * L * ∫ v : Velocity, exp (-(l/2) * ‖v‖^2) := by
  obtain ⟨hu,hv,_⟩ := oneVelocity_data hn h hf.toPositiveDensity
  obtain ⟨hw,hx⟩ := oneVelocity_power hn h hf.toPositiveDensity hp.le hi hm
  have hy : (fun v => f v * (g v/f v)^p) =ᵐ[volume]
      (fun v => f v * (oneVelocity hn P v/f v)^p) := by
    filter_upwards [he] with v hh
    simp only [hh]
  apply sum_gaussian (HolderConjugate.conjExponent hp) hl hf (hu.congr he.symm) _
    (hw.congr hy.symm) ((integral_congr_ae hy).trans_le hx)
  filter_upwards [he,hv] with v hh h₀
  exact h₀.trans_eq hh.symm

end FengWangKac.Sharp
