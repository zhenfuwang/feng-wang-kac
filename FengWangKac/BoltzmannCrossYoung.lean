import FengWangKac.BoltzmannCrossIdentity

/-! # Uniform deterministic control of the two terms on a cut -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}
variable {ν : Measure (Fin n → α)} [IsProbabilityMeasure ν]
variable {U V W : (Fin n → α) → ℝ} {I : Finset (Fin n)}
variable {T R L K : ℝ}
open InformationTheory

theorem cross_young (hn : 0 < n) (hB : 0 ≤ B) (hD : B ≤ D) (s : ℝ) :
    (n:ℝ)⁻¹ * |(1+B)*s| ≤ 2 + 2*((n:ℝ)⁻¹*D^2) + linearSquare n s := by
  have hc : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hc
  have hh : |(1+B)*s| ≤ 2*n + 2*D^2 + s^2 := by
    rw [abs_mul]
    have h₁ := sq_nonneg (|1+B| - |s|)
    rw [sub_sq,sq_abs,sq_abs] at h₁
    linarith only [h₁,pow_le_pow_left₀ hB hD 2,sq_nonneg (1-B),hc,sq_nonneg D,sq_nonneg s]
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le)).trans_eq ?_
  unfold linearSquare
  field_simp

theorem cross_bias (hn : 0 < n) (hB : 0 ≤ B) (hD : B ≤ D) (hu : |s| ≤ n*(b*B)) :
    (n:ℝ)⁻¹ * |s| ≤ n*b^2 + (n:ℝ)⁻¹*D^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hp.le)).trans ?_
  rw [inv_mul_cancel_left₀ hp.ne']
  exact (le_abs_self _).trans ((linear_young hn b B).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hD 2) (by positivity))))

omit [IsProbabilityMeasure μ] in
theorem MultKernel.split_bound (h : MultKernel μ g p A H) (hn : 0 < n) (hT : 0 < T)
    (hb : n*tailMean T p A ^ 2 = A^2) (I : Finset (Fin n)) (x : Fin n → α) :
    (n:ℝ)⁻¹ * |splitSum (crossPair H g T) I x| ≤
    2 + A^2 + 3*massCost g T x + crossScore μ H g T I x := by
  have hh := h.mass_range T I x
  have hv := cross_bias hn hh.1 hh.2 (h.cross_error hT I x)
  rw [hb] at hv
  rw [h.cross_identity T I x]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))).trans ?_
  rw [mul_add]
  unfold massCost crossScore rowScore
  linarith only [hv,cross_young hn hh.1 hh.2
    (∑ j ∈ Iᶜ, crossLinear μ H g T I x (x j))]

end FengWangKac.Boltzmann.Sums
