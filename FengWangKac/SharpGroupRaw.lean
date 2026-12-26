import FengWangKac.SharpGhostMoment
import FengWangKac.SharpRosenthalScalar

/-!
# Integer moments of nonnegative group sums

Only the first and last conditional moments are needed. In particular,
the last moment of an individual variable is allowed to grow like
the group size to the power r − 1.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] {d : α → ℝ}

theorem raw_statistic (hn : 0 < n) (hr : 0 < r) (hd : Test d) (hp : ∀ x, 0 ≤ d x)
    (s : Finset (Fin n)) :
    (∫ X, statistic d s X ^ r ∂law μ n) ≤
      momentScale r * (((n:ℝ) * ∫ y, d y ∂μ)^r + n * ∫ y, d y ^ r ∂μ) := by
  have h : ∀ t (X : Fin n → α), 0 ≤ statistic d t X := fun _ _ => sum_nonneg fun _ _ => hp _
  refine recursion hr hn (jump_pos r).le (integral_nonneg hp)
    (integral_nonneg fun y => pow_nonneg (hp y) r) (statistic d)
    (statistic_test hd) h (by simp [statistic]) ?_ s
  intro t i hi X
  simp_rw [statistic_insert d hi]
  simpa using conditional_step hr (h t X) hd hp (Test.const 0)
    (μ := μ) (by simp) (fun y => by simpa using mul_nonneg (h t X) (hp y))

def rawCost (r : ℕ) := (momentScale r * 2) ^ (r:ℝ)⁻¹

theorem rawCost_pos (r : ℕ) : 0 < rawCost r :=
  rpow_pos_of_pos (mul_pos (momentScale_pos r) zero_lt_two) _

theorem statistic_moment (hn : 0 < n) (hr : 0 < r) (hd : Test d) (hp : ∀ x, 0 ≤ d x)
    (hb : 0 ≤ B) (h₁ : (∫ y, d y ∂μ) ≤ B)
    (h₂ : (n:ℝ) * (∫ y, d y ^ r ∂μ) ≤ (n*B)^r) :
    Moment (law μ n) r (statistic d univ) (rawCost r * (n*B)) := by
  have h := statistic_test hd (univ : Finset (Fin n))
  refine ⟨mul_nonneg (rawCost_pos r).le (by positivity),
    ae_of_all _ (fun _ => sum_nonneg (fun _ _ => hp _)),h.meas.aemeasurable,
    (h.pow r).integ _,(raw_statistic hn hr hd hp univ).trans ?_⟩
  have he : rawCost r ^ r = momentScale r * 2 := by
    rw [rawCost,← Real.rpow_natCast,Real.rpow_inv_rpow
      (mul_pos (momentScale_pos r) zero_lt_two).le (by positivity)]
  rw [mul_pow (rawCost r),he]
  have h₃ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg hp))
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)) r
  exact (mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) (momentScale_pos r).le).trans_eq
    (by ring)

end FengWangKac.Sharp.Ghost
