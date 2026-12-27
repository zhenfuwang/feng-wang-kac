import FengWangKac.BoltzmannFlowApproximation

/-!
# Strong convergence of semigroups for increasing bounded forms

There is no uniform operator bound and the input need not have finite
limiting energy. The cutoff may vary over any directed semilattice.
-/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}

variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {S : ι → Form E}

theorem steps_contraction (A : Form E) (hh : 0 ≤ h) (k : ℕ) (x y : E) :
    dist (A.steps hh k x) (A.steps hh k y) ≤ dist x y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [steps_succ,steps_succ]
    exact le_trans (by simpa only [dist_eq_norm] using
      A.step_contraction hh (A.steps hh k x) (A.steps hh k y)) ih

theorem Increasing.approximation_limit (hm : Increasing S) (ht : 0 ≤ t)
    {m : ℕ} (h : 0 < (m:ℝ)) (x : E) :
    ∃ y, Tendsto (fun i => (S i).approximation ht h x) atTop (𝓝 y) := by
  let hr := div_nonneg ht h.le
  let hd := div_nonneg hr h.le
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (hm.step_cauchy hr x)
  obtain ⟨y,hy⟩ := hm.steps_limit hd (m*m) z
  refine ⟨y,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hz _ (half_pos hε),
    Metric.tendsto_nhds.mp hy _ (half_pos hε)] with i hi hj
  refine lt_of_le_of_lt (dist_triangle _ ((S i).steps hd (m*m) z) _) ?_
  rw [← add_halves ε]
  exact add_lt_add (((S i).steps_contraction _ _ _ _).trans_lt hi) hj

theorem Increasing.flow_cauchy (hm : Increasing S) (ht : 0 ≤ t) (x : E) :
    CauchySeq (fun i => (S i).flow t x) := by
  have hl : Tendsto (fun m : ℕ => 2 * √(‖x‖^2 / m)) atTop (𝓝 0) := by
    have hd : Tendsto (fun m : ℕ => ‖x‖^2 / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sqrt_zero,mul_zero] using hd.sqrt.const_mul 2
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨m,h₀,h₁⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hl.eventually (gt_mem_nhds he))).exists
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr h₀
  obtain ⟨y,hy⟩ := hm.approximation_limit ht hp x
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq _ he
  have ha (i) : dist ((S i).flow t x) ((S i).approximation ht hp x) < ε/3 :=
    ((S i).approximation_error ht hp x).trans_lt h₁
  refine ⟨N,fun i hi j hj => ?_⟩
  refine lt_of_le_of_lt (dist_triangle _ ((S i).approximation ht hp x) _) ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ ((S j).approximation ht hp x) _)) ?_
  rw [dist_comm ((S j).approximation ht hp x)]
  linarith only [ha i,ha j,hN i hi j hj]

theorem Increasing.flow_limit (hm : Increasing S) (ht : 0 ≤ t) (x : E) :
    ∃ y, Tendsto (fun i => (S i).flow t x) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete (hm.flow_cauchy ht x)

end Form
end FengWangKac.Boltzmann
