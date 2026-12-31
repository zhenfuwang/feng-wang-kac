import FengWangKac.BoltzmannHSLvProjection

/-! # Invariant convex sets for the limiting resolvent -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A B : Form E} {x y z : E} {h s t M K : ℝ} {C : Set E}
variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {S : ι → Form E}

omit [Nonempty ι] in
theorem cost_limit (hm : Form.Increasing S) (hh : 0 ≤ h) (x : E) :
    ∃ c, Tendsto (fun i => (S i).cost hh x) atTop (𝓝 c) := by
  let c i := (S i).cost hh x
  have hmono : Monotone c := fun i j hij =>
    sub_nonneg.mp ((sq_nonneg _).trans (Form.compare hh (hm hij) x))
  have hb : BddAbove (range c) := ⟨‖x‖^2,by
    rintro _ ⟨i,rfl⟩
    exact (S i).cost_le hh x⟩
  exact ⟨_,tendsto_atTop_ciSup hmono hb⟩

theorem step_mem (hm : Form.Increasing S) (hh : 0 < h) (hx : x ∈ C)
    (hp : Projects C (step S hh.le x) z) (hb : Smaller S z (step S hh.le x)) :
    step S hh.le x ∈ C := by
  let y := step S hh.le x
  obtain ⟨c,hc⟩ := cost_limit hm hh.le x
  have hr := step_limit hm hh.le x
  have hy (i : ι) : (S i).energy y ≤ (c-‖x-y‖^2)/h := by
    rw [le_div_iff₀ hh,mul_comm,le_sub_iff_add_le',← add_comm]
    refine le_of_tendsto_of_tendsto
      (((((energy_continuous (S i)).tendsto _).comp hr).const_mul h).add
        ((tendsto_const_nhds.sub hr).norm.pow 2)) hc ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    unfold Form.cost
    exact (add_le_add (mul_le_mul_of_nonneg_left (hm hj _) hh.le) le_rfl).trans_eq
      (add_comm _ _)
  have hz : ‖z-y‖^2 + c ≤ ‖z-x‖^2 + (c-‖x-y‖^2) := by
    refine le_of_tendsto (((tendsto_const_nhds.sub hr).norm.pow 2).add hc) ?_
    refine Eventually.of_forall fun i => ((S i).minimizing hh.le x z).trans ?_
    exact add_le_add le_rfl (by
      rw [mul_comm]
      exact (le_div_iff₀ hh).mp (hb _ hy i))
  rw [norm_sub_rev x y] at hz
  have he : ‖z-y‖^2 ≤ 0 := by linarith only [hz,hp.norm hx,sq_nonneg ‖y-z‖]
  have eq : z = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (he.antisymm (sq_nonneg _))))
  exact Set.mem_of_eq_of_mem eq.symm hp.mem

/-- Passage of the varying input through a strongly converging family of contractions. -/
theorem step_limit_of_tendsto (hm : Form.Increasing S) (hh : 0 ≤ h)
    {f : ι → E} (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun i => (S i).resolvent hh (f i)) atTop (𝓝 (step S hh x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp hf _ (half_pos hε),
    Metric.tendsto_nhds.mp (step_limit hm hh x) _ (half_pos hε)] with i hi hj
  refine lt_of_le_of_lt (dist_triangle _ ((S i).resolvent hh x) _) ?_
  rw [← add_halves ε]
  refine add_lt_add ?_ hj
  rw [dist_eq_norm]
  rw [dist_eq_norm] at hi
  exact ((S i).step_contraction hh _ _).trans_lt hi

theorem steps_limit_mem (hm : Form.Increasing S)
    (hc : ∀ h, ∀ hh : 0 < h, MapsTo (step S hh.le) C C) (hh : 0 < h)
    {f : ι → E} (hf : Tendsto f atTop (𝓝 x)) (hx : x ∈ C) (k : ℕ) :
    ∃ y ∈ C, Tendsto (fun i => (S i).steps hh.le k (f i)) atTop (𝓝 y) := by
  induction k with
  | zero => exact ⟨x,hx,hf⟩
  | succ k ih =>
    obtain ⟨y,hy,hz⟩ := ih
    exact ⟨_,hc h hh hy,by
      simp only [Form.steps_succ]
      exact step_limit_of_tendsto hm hh.le hz⟩

/-- A family of bounded approximations need not preserve the closed set.
Invariance of the limiting implicit steps suffices. -/
theorem flow_limit_mem (hm : Form.Increasing S) (hd : IsClosed C)
    (hc : ∀ h, ∀ hh : 0 < h, MapsTo (step S hh.le) C C)
    (ht : 0 ≤ t) (hx : x ∈ C) (hy : Tendsto (fun i => (S i).flow t x) atTop (𝓝 y)) :
    y ∈ C := by
  rcases ht.eq_or_lt with he|ht
  · subst t
    simp only [Form.flow_zero] at hy
    exact Set.mem_of_eq_of_mem (tendsto_nhds_unique hy tendsto_const_nhds) hx
  rw [← hd.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hl : Tendsto (fun m : ℕ => 2 * √(‖x‖^2 / m)) atTop (𝓝 0) := by
    have hq : Tendsto (fun m : ℕ => ‖x‖^2 / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [sqrt_zero,mul_zero] using hq.sqrt.const_mul 2
  obtain ⟨m,h₀,h₁⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hl.eventually (gt_mem_nhds hε))).exists
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr h₀
  have hh := div_pos ht hp
  obtain ⟨z,hz,hz'⟩ := steps_limit_mem hm hc (div_pos hh hp)
    (step_limit hm hh.le x) (hc _ hh hx) (m*m)
  exact ⟨z,hz,lt_of_le_of_lt (le_of_tendsto (hy.dist hz')
    (Eventually.of_forall fun i => (S i).approximation_error ht.le hp x)) h₁⟩

end ParticleFI
end FengWangKac.Boltzmann
