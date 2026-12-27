import FengWangKac.BoltzmannFlowLimit

/-! # Flow invariance from implicit steps and from zero energy -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}


theorem flow_closed (A : Form E) {K : Set E} (hc : IsClosed K)
    (hk : ∀ (h : ℝ) (hh : 0 ≤ h) (y : E), y ∈ K → A.resolvent hh y ∈ K)
    (ht : 0 ≤ t) (hx : x ∈ K) : A.flow t x ∈ K := by
  have hk' (h : ℝ) (hh : 0 ≤ h) (k : ℕ) (y : E) (hy : y ∈ K) : A.steps hh k y ∈ K := by
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [steps_succ]
      exact hk _ _ _ ih
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hd : Tendsto (fun m : ℕ => ‖x‖^2 / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun m : ℕ => 2 * √(‖x‖^2 / m)) atTop (𝓝 0) := by
    simpa only [sqrt_zero,mul_zero] using hd.sqrt.const_mul 2
  obtain ⟨m,h₀,h₁⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hl.eventually (gt_mem_nhds hε))).exists
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr h₀
  exact ⟨A.approximation ht hp x,hk' _ _ _ _ (hk _ _ _ hx),
    (A.approximation_error ht hp x).trans_lt h₁⟩

theorem op_eq_zero (hx : A.energy x = 0) : A.op x = 0 := by
  have hr := A.residual_bound zero_le_one x
  rw [hx,mul_zero] at hr
  have he := norm_eq_zero.mp (sq_eq_zero_iff.mp (hr.antisymm (sq_nonneg _)))
  have hs := A.residual zero_le_one x
  rw [he,one_smul,← sub_eq_zero.mp he] at hs
  exact hs.symm

theorem flow_fixed (ht : 0 ≤ t) (hx : A.energy x = 0) : A.flow t x = x := by
  have hv := A.flow_variation ht x x
  simp only [flow_zero,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,hx,
    zero_sub,neg_mul] at hv
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((hv.trans (neg_nonpos.mpr (mul_nonneg (A.nonneg _) ht))).antisymm (sq_nonneg _))))

end Form
end FengWangKac.Boltzmann
