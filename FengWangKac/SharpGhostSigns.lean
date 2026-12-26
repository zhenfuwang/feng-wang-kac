import FengWangKac.SharpGhostMoment

/-!
# A sign comparison after integrating auxiliary variables

The scale S is fixed by the primary labels. The conditional integer
moment of V is bounded by S^r. No independence is required between
the likelihood R and the test values.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}

variable {V : β → ℝ} {S K : ℝ} {R g : Mask n → β → ℝ}

theorem sign_bound (hR : ∀ s : Mask n, 0 ≤ᵐ[ν] R s)
    (hg : ∀ s : Mask n, 0 ≤ᵐ[ν] g s) (hv : Moment ν r V S)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1)
    (hm : ∀ᵐ t ∂ν, (∑ s, g s t ^ r) ≤ count n * K * V t ^ r) :
    ∀ᵐ t ∂ν, (∑ s, R s t ^ a * g s t) ≤ (∑ s, (R s t + 1) * S) +
      (count n * K * S / S^r) * V t ^ r := by
  rcases hv.scale.eq_or_lt with he|hs
  · filter_upwards [hv.vanish hr he.symm,hm,ae_all_iff.mpr hg] with t ht hw hu
    change V t = 0 at ht
    rw [ht,zero_pow hr.ne',mul_zero] at hw
    have hz (s : Mask n) : g s t = 0 := by
      have h := (single_le_sum (f := fun i => g i t ^ r)
        (fun i _ => pow_nonneg (hu i) r) (mem_univ s)).trans hw
      by_contra hne
      exact pow_ne_zero r hne (le_antisymm h (pow_nonneg (hu s) _))
    simp [hz,ht,zero_pow hr.ne',← he]
  filter_upwards [ae_all_iff.mpr hR,ae_all_iff.mpr hg,hm] with t hx hy hz
  refine (sum_le_sum (s := univ) (fun s _ => absorb_scaled (hx s) (hy s) hs ha hr har)).trans ?_
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [← sum_mul,← sum_div]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hz (pow_nonneg hs.le r)) hs.le).trans_eq ?_
  ring

private theorem absorbed_factor (hs : 0 ≤ S) (hK : 0 ≤ K) {I : ℝ} (hi : I ≤ S^r) :
    count n * K * S / S^r * I ≤ count n * K * S := by
  have hn := count_pos n
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ count n * K * S / S^r)).trans ?_
  rcases hs.eq_or_lt with h|h
  · simp [← h]
  exact le_of_eq (div_mul_cancel₀ _ (by positivity))

theorem average_signs [IsProbabilityMeasure ν] (hR : ∀ s : Mask n, 0 ≤ᵐ[ν] R s)
    (hi : ∀ s, Integrable (R s) ν) (hg : ∀ s : Mask n, 0 ≤ᵐ[ν] g s)
    (hl : ∀ s, Integrable (fun t => R s t ^ a * g s t) ν)
    (hv : Moment ν r V S) (hK : 0 ≤ K)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1)
    (hm : ∀ᵐ t ∂ν, (∑ s, g s t ^ r) ≤ count n * K * V t ^ r) :
    (∑ s, ∫ t, R s t ^ a * g s t ∂ν) ≤
      ∑ s, ((∫ t, R s t ∂ν) + 1 + K) * S := by
  have h₁ (s) := ((hi s).add'' (integrable_const (μ := ν) (1:ℝ))).mul_const S
  have h₂ := hv.integ.const_mul (count n * K * S / S^r)
  have hk := integrable_finset_sum univ (fun s _ => h₁ s)
  have h := integral_mono_ae (integrable_finset_sum univ (fun s _ => hl s)) (hk.add'' h₂)
    (sign_bound hR hg hv ha hr har hm)
  rw [integral_finset_sum _ (fun s _ => hl s),integral_add hk h₂,
    integral_finset_sum _ (fun s _ => h₁ s),integral_const_mul] at h
  refine h.trans ((add_le_add le_rfl (absorbed_factor hv.scale hK hv.bound)).trans_eq ?_)
  have he (s : Mask n) : (∫ t, (R s t + 1) * S ∂ν) = ((∫ t, R s t ∂ν) + 1) * S := by
    rw [integral_mul_const,integral_add (hi s) (integrable_const _)]
    simp
  simp_rw [he]
  simp only [add_mul,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,count]
  ring

end FengWangKac.Sharp.Ghost
