import FengWangKac.SharpLocalHolder

/-!
# Counts under an exchangeable change of density

A logarithmically weighted first moment controls row entropy. The third
moment controls the overlap of two exceptional rows.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m q : ℕ} {U : Set α} {r : (Fin m → α) → ℝ} {u A : ℝ}

omit [MeasurableSpace α] in
theorem count_nonneg (U : Set α) (X : Fin m → α) : 0 ≤ countTest U X :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem count_test (hu : MeasurableSet U) : Test (countTest (m := m) U) := by
  refine statistic_test (f := U.indicator (fun _ => (1:ℝ))) ?_ univ
  refine ⟨measurable_const.indicator hu,1,fun x => ?_⟩
  by_cases hx : x ∈ U <;> simp [hx]

def countScale (q : ℕ) := (momentScale q) ^ (q:ℝ)⁻¹

theorem countScale_pos (q : ℕ) : 0 < countScale q :=
  Real.rpow_pos_of_pos (momentScale_pos q) _

theorem Likelihood.log_count (h : Likelihood (law μ m) r u A)
    (hc : Real.HolderConjugate u q) (hm : 0 < m) (hq : 0 < q) (hu : MeasurableSet U) :
    let z := m * μ.real U
    (∫ X, logCost (r X) * countTest U X ∂law μ m) ≤
      A * (countScale q * (z + z ^ (q:ℝ)⁻¹)) := by
  intro z
  have hn := h.nonneg.mono fun _ hx => logCost_nonneg hx
  have hh := moment_test hn (h.log_integrable (Real.holderConjugate_iff.mp hc).1) h.one
    hc h.log_int h.weighted (count_test hu)
  exact hh.trans (mul_le_mul_of_nonneg_left (binomial hm hq hu) (zero_le_one.trans h.one))

theorem Likelihood.count_cube (h : Likelihood (law μ m) r u A)
    (hc : Real.HolderConjugate u q) (hm : 0 < m) (hq : 0 < q) (hu : MeasurableSet U) :
    let z := m * μ.real U
    (∫ X, r X * countTest U X ^ 3 ∂law μ m) ≤
      A * (momentScale (3*q) ^ (q:ℝ)⁻¹ * (z^3 + z ^ (q:ℝ)⁻¹)) := by
  intro z
  have hz : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hh := moment_test h.nonneg h.integrable h.one hc h.plain_int h.plain
    ((count_test hu).pow 3)
  simp only [abs_pow,← pow_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h.one))
  refine root_bound hq (integral_nonneg fun _ => by positivity)
    (momentScale_pos _).le (by positivity) (by positivity) ?_
  rw [← Real.rpow_natCast (z ^ (q:ℝ)⁻¹),Real.rpow_inv_rpow hz (by positivity : (q:ℝ) ≠ 0),
    ← pow_mul]
  exact binomial_moment (μ := μ) (r := 3*q) hm (by positivity) hu

end FengWangKac.Sharp
