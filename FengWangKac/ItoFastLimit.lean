import FengWangKac.ItoFastBound

/-! # Almost sure limits from fast second-moment increments -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Ito

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
  {s t r a b T c A B : ℝ} {D : Set Ω}

theorem fast_cauchy {f : ℕ → ℝ}
    (h : Summable (fun n => (4:ℝ)^n * (f (n+1) - f n)^2)) : CauchySeq f := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  have he (n : ℕ) (hn : m ≤ n) : dist (f n) (f (n+1)) ≤ (1/2 : ℝ)^n := by
    rw [dist_comm,Real.dist_eq]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 4^n)).mp
    refine (hm n hn).le.trans_eq ?_
    rw [pow_right_comm (1/2:ℝ) n 2,← mul_pow]
    norm_num
  apply (cauchySeq_shift m).mp
  refine cauchySeq_of_le_geometric (1/2) ((1/2:ℝ)^m) (by norm_num) ?_
  intro n
  rw [show n+1+m = n+m+1 by omega,← pow_add,add_comm m n]
  exact he _ (Nat.le_add_left _ _)

theorem fast_limit {f : ℕ → Ω → ℝ}
    (hi : ∀ n, Integrable (fun x => (f (n+1) x - f n x)^2) Q)
    (hb : ∀ᶠ n in atTop, (∫ x, (f (n+1) x - f n x)^2 ∂Q) ≤ c * speed n) :
    ∀ᵐ x ∂Q, Tendsto (fun n => f n x) atTop (𝓝 (limUnder atTop (fun n => f n x))) := by
  have hs := weighted_speed_summable (f := fun n => ∫ x, (f (n+1) x - f n x)^2 ∂Q)
    (fun n => integral_nonneg (fun x => sq_nonneg (f (n+1) x - f n x))) hb
  have ht : Summable (fun n => ∫ x, (4:ℝ)^n * (f (n+1) x - f n x)^2 ∂Q) := by
    simp_rw [integral_const_mul]
    exact hs
  obtain ⟨_,_,ha⟩ := summable_control
    (f := fun n x => (4:ℝ)^n * (f (n+1) x - f n x)^2) (fun n => (hi n).const_mul (4^n))
    (fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)) ht
  filter_upwards [ha] with x hx
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (fast_cauchy (f := fun n => f n x) hx.1))

end FengWangKac.Ito
