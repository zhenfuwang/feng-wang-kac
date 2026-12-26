import FengWangKac.ParticleDissipationLimitIntegral

/-!
# A weighted L² estimate from bounded tests

Truncate the ratio D/S itself on increasing measurable sets. Testing
against its rescaling gives the same bound at every cutoff, so the
monotone limit proves square integrability as well as the estimate.
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Topology

namespace FengWangKac.Sharp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {D S : α → ℝ} {C : ℝ}

def TestBound (μ : Measure α) (D S : α → ℝ) (C : ℝ) : Prop :=
  ∀ b : α → ℝ, Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    (∫ x, b x * D x ∂μ)^2 ≤ C * ∫ x, b x ^ 2 * S x ∂μ

theorem TestBound.scaled (h : TestBound μ D S C) {b : α → ℝ} {B : ℝ}
    (hm : Measurable b) (hp : 0 < B) (hb : ∀ x, ‖b x‖ ≤ B) :
    (∫ x, b x * D x ∂μ)^2 ≤ C * ∫ x, b x ^ 2 * S x ∂μ := by
  have hw := h (fun x => b x / B) (hm.div_const _) (fun x => by
    rw [norm_div,Real.norm_of_nonneg hp.le,div_le_one hp]
    exact hb x)
  simp_rw [div_pow,div_mul_eq_mul_div,integral_div,div_pow] at hw
  field_simp at hw
  exact hw

theorem TestBound.dual (h : TestBound μ D S C) (hC : 0 ≤ C)
    (hi : Integrable D μ) (hm : AEMeasurable S μ) (hs : ∀ᵐ x ∂μ, 0 < S x) :
    Integrable (fun x => (D x)^2 / S x) μ ∧ (∫ x, (D x)^2 / S x ∂μ) ≤ C := by
  let u := fun x => D x / S x
  have hu : AEMeasurable u μ := hi.aemeasurable.div hm
  let v := hu.mk u
  have hv : Measurable v := hu.measurable_mk
  let b := fun (n : ℕ) x => if |v x| ≤ (n:ℝ)+1 then v x else 0
  have hb (n : ℕ) : Measurable (b n) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hv)
      measurable_const) hv measurable_const
  have hk (n : ℕ) (x : α) : ‖b n x‖ ≤ (n:ℝ)+1 := by
    rw [Real.norm_eq_abs]
    unfold b
    split
    · assumption
    rw [abs_zero]
    positivity
  let X := fun (n : ℕ) x => b n x * D x
  have hX (n : ℕ) : Integrable (X n) μ :=
    hi.bdd_mul (hb n).aestronglyMeasurable ⟨_,hk n⟩
  have he (n : ℕ) : X n =ᵐ[μ] fun x => b n x ^ 2 * S x := by
    filter_upwards [hu.ae_eq_mk,hs] with x hx hsx
    change u x = v x at hx
    unfold X b
    split
    · rw [← hx]
      unfold u
      field_simp
    simp
  have hw (n : ℕ) : (∫ x, X n x ∂μ) ≤ C := by
    have ht := h.scaled (hb n) (by positivity) (hk n)
    rw [← integral_congr_ae (he n)] at ht
    change (∫ x, X n x ∂μ)^2 ≤ _ at ht
    by_contra! hc
    nlinarith only [hc,hC,ht]
  have hn (n : ℕ) : 0 ≤ᵐ[μ] X n := by
    filter_upwards [he n,hs] with x hx hp
    exact (mul_nonneg (sq_nonneg _) hp.le).trans_eq hx.symm
  have hmono : ∀ᵐ x ∂μ, Monotone fun n => X n x := by
    filter_upwards [ae_all_iff.mpr hn] with x hx n m hnm
    change X n x ≤ X m x
    by_cases ht : |v x| ≤ (n:ℝ)+1
    · have ht' := ht.trans (add_le_add_right (Nat.cast_le.mpr hnm) 1)
      simp only [X,b,if_pos ht,if_pos ht',le_rfl]
    have hz : X n x = 0 := by simp [X,b,ht]
    rw [hz]
    exact hx m
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => X n x) atTop (𝓝 (D x ^ 2 / S x)) := by
    filter_upwards [hu.ae_eq_mk] with x hx
    change u x = v x at hx
    obtain ⟨n,hn⟩ := exists_nat_ge |v x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have ht : |v x| ≤ (m:ℝ)+1 := hn.trans
      ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one))
    simp only [X,b,if_pos ht]
    rw [← hx]
    unfold u
    ring
  have hy := ParticleDissipationLimit.integrable_of_finite_sup hX hn hmono hl
    (lt_of_le_of_lt (iSup_le (fun n => ENNReal.ofReal_le_ofReal (hw n))) ENNReal.ofReal_lt_top)
  exact ⟨hy,le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hX hy hmono hl) hw⟩

end FengWangKac.Sharp
