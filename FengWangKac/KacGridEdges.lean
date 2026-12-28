import FengWangKac.KacGridTail

/-! # Eventual control of every adjacent increment on each compact interval -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace FengWangKac.KacProcess.Grid

variable {E Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
variable {n k m M : ℕ} {s t r A B C δ : ℝ} {Y : ℝ → Ω → ℝ}

def Edges [PseudoMetricSpace E] (Z : ℝ → E) (M n : ℕ) : Prop :=
  ∀ k < M * count n, dist (Z (point n (k+1))) (Z (point n k)) ≤ tolerance n

def Regular [PseudoMetricSpace E] (Z : ℝ → E) : Prop :=
  ∀ M : ℕ, ∀ᶠ n in atTop, Edges Z M n

def exceptional (Y : ℝ → Ω → ℝ) (M n : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (M * count n), bad Y n (point n k) (point n (k+1))

theorem exception_bound (h : Tail Q Y A) (M n : ℕ) :
    Q.real (exceptional Y M n) ≤ (M * A) * (64/81 : ℝ)^n := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hb (k : ℕ) := h n (point_nonneg n k) ((point_mono n).monotone (Nat.le_succ k))
    (by rw [point_succ,add_sub_cancel_left])
  refine (Finset.sum_le_sum (fun k _ => hb k)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,mul_assoc,
    ← mul_assoc (count n : ℝ),count_width]
  ring

theorem regular [IsFiniteMeasure Q] (h : FourthModulus Q Y) :
    ∀ᵐ x ∂Q, Regular (fun t => Y t x) := by
  obtain ⟨A,hA,hb⟩ := tail h
  apply ae_all_iff.mpr
  intro M
  filter_upwards [eventually_clear _ (mul_nonneg (Nat.cast_nonneg M) hA)
    (exception_bound hb M)] with x hx
  filter_upwards [hx] with n hn
  intro k hk
  exact good_distance (fun he => hn <| mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,he⟩)

end FengWangKac.KacProcess.Grid
