import FengWangKac.SharpGhostSigns

/-!
# Integrability of each swapped test

The pointwise sign comparison supplies an integrable majorant for
every summand. In particular, no square integrability under the
likelihood is assumed.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}

variable {V : β → ℝ} {S K : ℝ} {R g : Mask n → β → ℝ}

theorem sign_integrable [IsProbabilityMeasure ν] (hR : ∀ s : Mask n, 0 ≤ᵐ[ν] R s)
    (hi : ∀ s, Integrable (R s) ν) (hg : ∀ s : Mask n, 0 ≤ᵐ[ν] g s)
    (hl : ∀ s, AEMeasurable (g s) ν)
    (hv : Moment ν r V S)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1)
    (hm : ∀ᵐ t ∂ν, (∑ s, g s t ^ r) ≤ count n * K * V t ^ r) (s : Mask n) :
    Integrable (fun t => R s t ^ a * g s t) ν := by
  have h₁ (s) := ((hi s).add'' (integrable_const (μ := ν) (1:ℝ))).mul_const S
  have h₂ := hv.integ.const_mul (count n * K * S / S^r)
  have hk := integrable_finset_sum univ (fun s _ => h₁ s)
  refine (hk.add'' h₂).mono' (((hi s).aemeasurable.pow_const a).mul
    (hl s)).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hR,ae_all_iff.mpr hg,sign_bound hR hg hv ha hr har hm]
    with t hx hy h
  have hn (i : Mask n) (_ : i ∈ univ) : 0 ≤ R i t ^ a * g i t :=
    mul_nonneg (Real.rpow_nonneg (hx i) _) (hy i)
  rw [Real.norm_of_nonneg (hn s (mem_univ _))]
  exact (single_le_sum hn (mem_univ s)).trans h

end FengWangKac.Sharp.Ghost
