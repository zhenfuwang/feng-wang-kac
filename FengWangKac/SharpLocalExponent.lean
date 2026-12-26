import FengWangKac.SharpLocalHolder

/-!
# Choosing the even test exponent from the available likelihood moment
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

theorem even_exponent {p : ℝ} (hp : 1 < p) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : ℝ, Real.HolderConjugate u (↑(2*n):ℝ) ∧
      1 < u ∧ u < intermediatePower p := by
  have hp' := zero_lt_one.trans hp
  have ht : 1 < intermediatePower p := lt_add_of_pos_right _
    (mul_pos (sub_pos.mpr hp) (by positivity))
  let s := intermediatePower p
  have hs : 0 < s - 1 := sub_pos.mpr ht
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (s - 1))
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  let q : ℝ := ↑(2*n)
  have hq : (n:ℝ) ≤ q - 1 := by
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn₀
    unfold q
    push_cast
    linarith
  have hq' : 1 < q := by linarith
  have hc : Real.HolderConjugate q (q / (q - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq').mpr rfl
  refine ⟨n,hn₀,_,hc.symm,(Real.holderConjugate_iff.mp hc.symm).1,?_⟩
  have h := (div_lt_iff₀ hs).mp (lt_of_lt_of_le hn hq)
  change q / (q - 1) < s
  rw [div_lt_iff₀ (sub_pos.mpr hq')]
  linarith only [h]

theorem Likelihood.entropy_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {r : α → ℝ} {u A : ℝ} {q : ℕ}
    (hl : Likelihood μ r u A) (hc : Real.HolderConjugate u q)
    (hi : Integrable (fun x => r x * log (r x)) μ) :
    (∫ x, r x * log (r x) ∂μ) ≤ A := by
  have hn := hl.nonneg.mono fun _ hx => logCost_nonneg hx
  have hw := hl.log_integrable (Real.holderConjugate_iff.mp hc).1
  have h := moment_test hn hw hl.one hc hl.log_int hl.weighted (Test.const 1)
  refine (integral_mono_ae hi hw ?_).trans ?_
  · filter_upwards [hl.nonneg] with x hx
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hx
  simpa using h

end FengWangKac.Sharp
