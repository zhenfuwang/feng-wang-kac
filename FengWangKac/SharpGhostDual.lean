import FengWangKac.SharpGhostPerspective
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Duality for the random denominator
-/

noncomputable section
open MeasureTheory Filter Real
namespace FengWangKac.Sharp.Ghost

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q C : ℝ}

theorem perspective_of_tests {F S : α → ℝ} (hq : 1 < q)
    (hf : Measurable F) (hs : Measurable S)
    (hp : ∀ x, 0 ≤ F x) (hn : ∀ x, 0 ≤ S x)
    (ht : ∀ R : α → ℝ, Measurable R → (∀ x, 0 ≤ R x) → (∃ b, ∀ x, R x ≤ b) →
      Integrable (fun x => R x^(1-q⁻¹)*F x) μ ∧ Integrable (fun x => R x * S x) μ ∧
        (∫ x, R x^(1-q⁻¹)*F x ∂μ) ≤ (∫ x, R x * S x ∂μ) + C) :
    Integrable (fun x => F x^q / S x^(q-1)) μ ∧
      (∫ x, F x^q / S x^(q-1) ∂μ) ≤ 2^q * C := by
  let G (x : α) := (F x/(2*S x))^q
  have hg : Measurable G := (hf.div (measurable_const.mul hs)).pow_const q
  have hg' (x) : 0 ≤ G x :=
    rpow_nonneg (div_nonneg (hp x) (mul_nonneg zero_le_two (hn x))) q
  let A (k : ℕ) := {x | G x ≤ k}
  have hc : AECover μ atTop A := by
    refine ⟨ae_of_all _ (fun x => ?_),fun _ => measurableSet_le hg measurable_const⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (G x)
    exact (eventually_ge_atTop n).mono fun k hk => hn.trans (by exact_mod_cast hk)
  have hB (k : ℕ) : IntegrableOn (fun x => G x * S x) (A k) μ ∧
      (∫ x in A k, G x * S x ∂μ) ≤ C := by
    let R := (A k).indicator G
    have hR : Measurable R := hg.indicator (hc.measurableSet k)
    have h0 (x) : 0 ≤ R x := Set.indicator_nonneg (fun x _ => hg' x) x
    have h1 (x) : R x ≤ k := by
      by_cases h : x ∈ A k
      · simpa only [R,Set.indicator_of_mem h] using (show G x ≤ k from h)
      simp [R,h]
    obtain ⟨hf,hi,he⟩ := ht R hR h0 ⟨k,h1⟩
    have heq : (A k).indicator (fun x => G x * S x) = fun x => R x * S x := by
      funext x
      by_cases hx : x ∈ A k <;> simp [R,hx]
    rw [← integrable_indicator_iff (hc.measurableSet k),← integral_indicator (hc.measurableSet k),heq]
    have hle (x) : 2 * (R x*S x) ≤ R x ^ (1-q⁻¹) * F x := by
      by_cases hx : x ∈ A k
      · simpa only [R,Set.indicator_of_mem hx,G] using perspective_le (hp x) (hn x) hq
      rw [show R x = 0 from Set.indicator_of_notMem hx _,zero_mul,mul_zero]
      exact mul_nonneg (rpow_nonneg le_rfl _) (hp x)
    have h := (integral_mono (hi.const_mul 2) hf hle).trans he
    rw [integral_const_mul] at h
    exact ⟨hi,by linarith⟩
  have hb := Eventually.of_forall (f := atTop) (fun k => (hB k).2)
  have hi := hc.integrable_of_integral_bounded_of_nonneg_ae C (fun k => (hB k).1)
    (ae_of_all _ fun x => mul_nonneg (hg' x) (hn x)) hb
  have he := le_of_tendsto (hc.integral_tendsto_of_countably_generated hi) hb
  simp_rw [fun x => perspective_scale (hp x) (hn x) hq]
  rw [integral_const_mul]
  exact ⟨hi.const_mul _,mul_le_mul_of_nonneg_left he (by positivity)⟩

end FengWangKac.Sharp.Ghost
