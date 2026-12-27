import FengWangKac.BoltzmannRowSwap

/-! # An exponential bound for the random conditional variance -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem row_close {x y : Fin n → α} (hx : HasRows μ H x) (hy : HasRows μ H y)
    (ht : 0 ≤ t) (he : 32*t*A ≤ 1) (hb : rowEnergy μ H y ≤ 4*A) :
    exp (t * rowEnergy μ H x) ≤ exp 1 * exp (2*t*rowDifference μ H (x,y)) := by
  rw [← exp_add,exp_le_exp]
  have hh := square_sub (hx.sum.sub hy.sum) hy.sum.neg
  have hu : rowEnergy μ H x ≤ 2*(rowDifference μ H (x,y) + rowEnergy μ H y) := by
    simpa only [Pi.sub_apply,Pi.neg_apply,sub_neg_eq_add,sub_add_cancel,neg_sq] using hh
  linarith only [he,mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_left hb ht]

theorem Centered.row_exponential (hc : Centered μ H) (hN : 0 < N) (hn : n ≤ N)
    (hG : MeasurableSet G) (hp : 3/4 ≤ (law μ n).real G)
    (hi : MemLp H 2 (μ.prod μ)) (ha : (∫ z, H z ^ 2 ∂μ.prod μ) ≤ A)
    (hr : ∀ x ∈ G, HasRows μ H x) (hb : ∀ x ∈ G, ∑ i, rowSquare μ H (x i) ≤ A*N) :
    let f := fun x => exp ((linearScale A / N) * rowEnergy μ H x)
    Integrable (G.indicator f) (law μ n) ∧
    (∫ x, G.indicator f x ∂law μ n) ≤ 2*exp 1 * exp (1/2) := by
  intro f
  have hA := (integral_nonneg (μ := μ.prod μ) (fun z => sq_nonneg (H z))).trans ha
  let K := (1+A)*N
  let t := linearScale A / N
  have hK : 0 < K := by unfold K; positivity
  have ht : 0 ≤ t := div_nonneg (linearScale_pos hA).le (Nat.cast_nonneg _)
  have he : 32*t*K ≤ 1 := (linearScale_eq hA hN).le
  have hh : A*N ≤ K := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)
  have hcap (x : Fin n → α) (hx : x ∈ G) := (hb x hx).trans hh
  let F := fun z : Copies n α => exp (2*t*rowDifference μ H z)
  have hu := exchange_estimate (μ := μ) (F := F) (hG.prod hG)
    (measurable_const.mul hc.rowDifference_meas).exp (fun _ => (exp_pos _).le)
    (exp_pos (1/2)).le (fun z hz => row_swap z (hr _ hz.1) (hr _ hz.2)
      (hcap _ hz.1) (hcap _ hz.2) ht he)
  obtain ⟨hi',hv⟩ := hc.row_variance hi ha n
  have hv' : (∫ y, rowEnergy μ H y ∂law μ n) ≤ K := by
    refine hv.trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ N) hA) ?_)
    rw [mul_comm]
    exact hh
  refine local_comparison (f := f) (F := F) (Z := fun z => √(rowEnergy μ H z.2)) hG hp
    (measurable_const.mul hc.rowEnergy_meas).exp (fun _ => (exp_pos _).le)
    (fun _ => (exp_pos _).le) hK (exp_pos 1).le
    (ae_of_all _ fun _ _ => ?_) (fun x hx y hy h => ?_) hu.1 hu.2
  · simp_rw [Real.sq_sqrt (rowEnergy_nonneg μ H _)]
    exact ⟨hi',hv'⟩
  · rw [Real.sq_sqrt (rowEnergy_nonneg μ H _)] at h
    exact row_close (hr x hx) (hr y hy) ht he h

end FengWangKac.Boltzmann.Sums
