import FengWangKac.BoltzmannResolvent
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Strong convergence of implicit time steps along increasing quadratic forms -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}

variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {S : ι → Form E}

def Increasing (S : ι → Form E) : Prop :=
  ∀ ⦃i j⦄, i ≤ j → ∀ x, (S i).energy x ≤ (S j).energy x

theorem Increasing.step_cauchy (hm : Increasing S) (hh : 0 ≤ h) (x : E) :
    CauchySeq (fun i => (S i).resolvent hh x) := by
  let c i := (S i).cost hh x
  have hmono : Monotone c := fun i j hij =>
    sub_nonneg.mp ((sq_nonneg _).trans (compare hh (hm hij) x))
  have hb : BddAbove (range c) := ⟨‖x‖^2,by
    rintro _ ⟨i,rfl⟩
    exact (S i).cost_le hh x⟩
  have hc := (tendsto_atTop_ciSup hmono hb).cauchySeq
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨i,hi⟩ := Metric.cauchySeq_iff'.mp hc (ε^2) (pow_pos hε 2)
  refine ⟨i,fun j hij => ?_⟩
  rw [dist_eq_norm]
  have hji := hi j hij
  rw [Real.dist_eq] at hji
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((compare hh (hm hij) x).trans_lt
    ((le_abs_self (c j - c i)).trans_lt hji))

def steps (A : Form E) (hh : 0 ≤ h) (k : ℕ) (x : E) := ((A.resolvent hh)^[k]) x

@[simp] theorem steps_zero (A : Form E) (hh : 0 ≤ h) (x : E) : A.steps hh 0 x = x := rfl

theorem steps_succ (A : Form E) (hh : 0 ≤ h) (k : ℕ) (x : E) :
    A.steps hh (k+1) x = A.resolvent hh (A.steps hh k x) :=
  Function.iterate_succ_apply' _ _ _

theorem Increasing.steps_limit (hm : Increasing S) (hh : 0 ≤ h) (k : ℕ) (x : E) :
    ∃ y, Tendsto (fun i => (S i).steps hh k x) atTop (𝓝 y) := by
  induction k with
  | zero => exact ⟨x,tendsto_const_nhds⟩
  | succ k ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (hm.step_cauchy hh y)
    refine ⟨z,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp hy _ (half_pos hε),
      Metric.tendsto_nhds.mp hz _ (half_pos hε)] with i hi hi'
    rw [steps_succ]
    refine lt_of_le_of_lt (dist_triangle _ ((S i).resolvent hh y) _) ?_
    rw [← add_halves ε]
    refine add_lt_add ?_ hi'
    rw [dist_eq_norm]
    rw [dist_eq_norm] at hi
    exact ((S i).step_contraction _ _ _).trans_lt hi

end Form
end FengWangKac.Boltzmann
