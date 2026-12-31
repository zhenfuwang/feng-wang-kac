import FengWangKac.BoltzmannHSEhProximity

/-! # A measurable choice from the fibers of a closed relation -/

noncomputable section
open TopologicalSpace MeasureTheory Filter Set
open scoped Topology

namespace FengWangKac.Boltzmann.Fisher.Hessian.Selection

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {R : X → Y → Prop}

private def Approx (R : X → Y → Prop) (n : ℕ) :=
  {u : X → Y // Measurable u ∧ ∀ x, Near R x (u x) ((1/2:ℝ)^n)}

private theorem refine_approx [Nonempty Y] (hr : IsClosed {z : X × Y | R z.1 z.2})
    (n : ℕ) (u : Approx R n) :
    ∃ w : Approx R (n+1), ∀ x, dist (u.val x) (w.val x) ≤ 2 * (1/2:ℝ)^n := by
  obtain ⟨w,hw,hn,hd⟩ := next_approx hr u.property.1
    (show 0 < (1/2:ℝ)^(n+1) by positivity) u.property.2
  refine ⟨⟨w,hw,hn⟩, fun x => (hd x).trans ?_⟩
  rw [pow_succ]
  linarith only [show (0:ℝ) ≤ (1/2:ℝ)^n by positivity]

/-- A closed relation into a compact metric space with nonempty fibers admits
a Borel selector. The approximating centers need not be in the fibers. -/
theorem measurable_choice [Nonempty Y] (hr : IsClosed {z : X × Y | R z.1 z.2})
    (hne : ∀ x, ∃ y, R x y) :
    ∃ u : X → Y, Measurable u ∧ ∀ x, R x (u x) := by
  classical
  obtain ⟨u₀,hm,h₀⟩ := first_approx hr hne
  let start : Approx R 0 := ⟨u₀,hm,by simpa using h₀⟩
  let U : ∀ n, Approx R n :=
    Nat.rec (motive := fun n => Approx R n) start
      (fun n u => (refine_approx hr n u).choose)
  have hd (n : ℕ) (x : X) :
      dist ((U n).val x) ((U (n+1)).val x) ≤ 2 * (1/2:ℝ)^n :=
    (refine_approx hr n (U n)).choose_spec x
  have hu (x : X) : ∃ y, Tendsto (fun n => (U n).val x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2:ℝ) 2 (by norm_num)
      (fun n => hd n x))
  choose u ht using hu
  refine ⟨u, measurable_of_tendsto_metrizable (fun n => (U n).property.1)
    (tendsto_pi_nhds.mpr ht),fun x => ?_⟩
  choose z hz hz' using fun n => (U n).property.2 x
  have hzlim : Tendsto z atTop (𝓝 (u x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).add
      (tendsto_iff_dist_tendsto_zero.mp (ht x))
    rw [zero_add] at he
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he
    exact (dist_triangle _ ((U n).val x) _).trans
      (add_le_add ((dist_comm _ _).trans_le (hz' n)) le_rfl)
  have hr' : IsClosed {y | R x y} := hr.preimage
    (show Continuous (fun y : Y => (x,y)) from continuous_const.prodMk continuous_id)
  exact hr'.mem_of_tendsto hzlim (Eventually.of_forall hz)

end FengWangKac.Boltzmann.Fisher.Hessian.Selection
