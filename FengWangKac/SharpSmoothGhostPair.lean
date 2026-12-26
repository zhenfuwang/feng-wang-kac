import FengWangKac.SharpSmoothGhostSwap

/-!
# A weighted comparison of two independent copies

The fluctuating sum of differences is controlled by the sum of
individual squares at both samples. The likelihood may be correlated
with the entire first sample.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n r : ℕ} {a : ℝ} {R : (Fin n → α) → ℝ}

def value (u : Fin n → α → E) (X : Fin n → α) := ∑ i, u i (X i)

def weight (u : Fin n → α → E) (X : Fin n → α) := ∑ i, ‖u i (X i)‖^2

omit [InnerProductSpace ℝ E] in
theorem sign_identity (u : Fin n → α → E) (X Y : Fin n → α) (s : Mask n) :
    value u (mix s X Y) - value u (mix s Y X) =
      partialSum (fun i => u i (X i) - u i (Y i)) univ s := by
  unfold value partialSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [term,mix,hi]

omit [InnerProductSpace ℝ E] in
theorem weight_identity (u : Fin n → α → E) (X Y : Fin n → α) (s : Mask n) :
    weight u (mix s X Y) + weight u (mix s Y X) = weight u X + weight u Y := by
  unfold weight
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [mix,hi,add_comm]

omit [InnerProductSpace ℝ E] in
theorem difference_weight (u : Fin n → α → E) (X Y : Fin n → α) :
    (∑ i, ‖u i (X i) - u i (Y i)‖^2) ≤ 2 * (weight u X + weight u Y) := by
  unfold weight
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖u i (X i)‖ - ‖u i (Y i)‖)]

def left (u : Fin n → α → E) (R : (Fin n → α) → ℝ) (a : ℝ)
    (z : (Fin n → α) × (Fin n → α)) :=
  R z.1 ^ a * ‖value u z.1 - value u z.2‖^2

def right (u : Fin n → α → E) (R : (Fin n → α) → ℝ) (r : ℕ)
    (z : (Fin n → α) × (Fin n → α)) :=
  (R z.1 + 1 + signConstant r) * (2 * (weight u z.1 + weight u z.2))

theorem weighted_pair (u : Fin n → α → E) (X Y : Fin n → α) (ha : 0 ≤ a)
    (hr : 0 < r) (h : a + (r:ℝ)⁻¹ ≤ 1) (hR : ∀ s, 0 ≤ R (mix s X Y)) :
    (∑ s, left u R a (exchange s (X,Y))) ≤ ∑ s, right u R r (exchange s (X,Y)) := by
  simp only [left,right,exchange,sign_identity,weight_identity]
  have hc := signConstant_pos r
  refine (weighted_sign (fun i => u i (X i) - u i (Y i)) hR ha hr h).trans ?_
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (difference_weight u X Y)
    (add_nonneg (add_nonneg (hR s) zero_le_one) hc.le)

theorem double_bound [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (u : Fin n → α → E) (ha : 0 ≤ a) (hr : 0 < r) (h : a + (r:ℝ)⁻¹ ≤ 1)
    (hR : 0 ≤ᵐ[law μ n] R) (hl : Integrable (left u R a) (doubleLaw μ n))
    (ht : Integrable (right u R r) (doubleLaw μ n)) :
    (∫ z, left u R a z ∂doubleLaw μ n) ≤ ∫ z, right u R r z ∂doubleLaw μ n := by
  refine signed_comparison hl ht ?_
  have hw : ∀ᵐ z ∂doubleLaw μ n, ∀ s, 0 ≤ R (mix s z.1 z.2) :=
    ae_all_iff.mpr fun s => (mix_law s).quasiMeasurePreserving.ae hR
  filter_upwards [hw] with z hz
  exact weighted_pair u z.1 z.2 ha hr h hz

end FengWangKac.Sharp.Ghost
