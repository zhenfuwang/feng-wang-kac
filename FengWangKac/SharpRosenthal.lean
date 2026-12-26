import FengWangKac.SharpRosenthalDecouple
import FengWangKac.SharpRosenthalMoments
import FengWangKac.SharpRosenthalCenter
import FengWangKac.SharpRosenthalScale

/-!
# The centered pair inequality for all even exponents

The constant depends only on the exponent. All probability spaces,
sample sizes and admissible row caps share the same constant.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r : ℕ} {K : ℝ}

theorem centered_moment (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (hb : ∀ z, |H z| ≤ 1) (hK : 1 ≤ K)
    (hv : ∀ᵐ x ∂μ, rowVariance μ H x ≤ K/m) :
    let u := ∫ z, H z ^ 2 ∂μ.prod μ
    let q := 2*r
    (∫ X, |offDiagonal (center μ H) X| ^ q ∂law μ m) ^ (q:ℝ)⁻¹ ≤
      pairScale r * (m * √u + √K * ((m:ℝ)^2 * u) ^ (q:ℝ)⁻¹) := by
  intro u q
  have hu : u = variance μ H := integral_prod _ ((h.pow 2).integ (μ.prod μ))
  have hka := zero_lt_one.trans_le hK
  have hkb : 1 ≤ 16 * K := by linarith
  have ha : variance μ H ≤ K/m :=
    (integral_mono_ae ((rowVariance_test h μ).integ μ) (integrable_const _) hv).trans_eq (by simp)
  have hbound (z) : center μ H z ^ 2 ≤ 16 * K := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (center_bound h hb μ z) 2
    rw [sq_abs] at hsq
    linarith
  have hvar : ∀ᵐ x ∂μ, rowVariance μ (center μ H) x ≤ 16*K/m := by
    filter_upwards [hv] with x hx
    rw [mul_div_assoc]
    have hkm : 0 ≤ K/m := by positivity
    linarith only [center_row h μ x,ha,hx,hkm]
  rw [hu]
  have hD := decouple (center_test h μ)
    (split_moment hm hr (center_test h μ) (center_symm hs μ) (center_zero h μ) hkb hbound hvar)
  exact moment_root hr (by positivity) hka.le (variance_nonneg μ H)
    (integral_nonneg fun _ => by positivity)
    (hD.trans (moment_scale hka.le (variance_nonneg μ H)
      (variance_nonneg μ _) (center_variance h μ) r))

end FengWangKac.Sharp.Rosenthal
