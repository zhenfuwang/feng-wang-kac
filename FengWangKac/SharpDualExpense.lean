import FengWangKac.SharpDualComparison

/-! # Weighted dual costs under addition and domination -/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {N : ℕ} {μ : Measure Velocity} {R : Configuration N → ℝ}
  {a B D : ℝ} {C F : Configuration N → Configuration N}

theorem dualSq_add (v x y : Velocity) :
    dualSq v (x+y) ≤ 2 * (dualSq v x + dualSq v y) := by
  rw [← raiseDual_sq,← raiseDual_sq,← raiseDual_sq,map_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖raiseDual v x‖-‖raiseDual v y‖)])

theorem expense_measurable (a : ℝ) (hr : Measurable R) (hc : Measurable C) :
    Measurable (expense R a C) := by
  have hu (j : Fin N) : Measurable (fun V : Configuration N => dualSq (V j) (C V j)) := by
    simp_rw [← raiseDual_sq]
    have hm := continuous_raiseDual.measurable.comp ((measurable_pi_apply j).prodMk
      ((measurable_pi_apply j).comp hc))
    exact hm.norm.pow_const 2
  exact (hr.pow_const a).mul (measurable_inverseCube.mul
    (Finset.measurable_fun_sum (f := fun j (V : Configuration N) => dualSq (V j) (C V j))
      univ (fun j _ => hu j)))

structure ExpenseBound (μ : Measure Velocity) (R : Configuration N → ℝ) (a : ℝ)
    (C : Configuration N → Configuration N) (B : ℝ) : Prop where
  meas : Measurable C
  int : Integrable (expense R a C) (law μ N)
  bound : (∫ V, expense R a C V ∂law μ N) ≤ B

theorem expense_of_le {Y : Configuration N → ℝ}
    (hr : Measurable R) (hp : 0 ≤ᵐ[law μ N] R) (hc : Measurable C)
    (hi : Integrable Y (law μ N)) (hb : (∫ V, Y V ∂law μ N) ≤ B)
    (hu : expense R a C ≤ᵐ[law μ N] Y) : ExpenseBound μ R a C B := by
  have hx : Integrable (expense R a C) (law μ N) := by
    refine hi.mono' (expense_measurable a hr hc).aestronglyMeasurable ?_
    filter_upwards [hp,hu] with V hv hV
    rw [Real.norm_of_nonneg (expense_nonneg hv a C)]
    exact hV
  exact ⟨hc,hx,(integral_mono_ae hx hi hu).trans hb⟩

theorem ExpenseBound.add (h : ExpenseBound μ R a C B) (k : ExpenseBound μ R a F D)
    (hr : Measurable R) (hp : 0 ≤ᵐ[law μ N] R) : ExpenseBound μ R a (C+F) (2*(B+D)) := by
  have hi := (h.int.add'' k.int).const_mul (2:ℝ)
  refine expense_of_le hr hp (h.meas.add k.meas) hi ?_ ?_
  · rw [integral_const_mul,integral_add h.int k.int]
    exact mul_le_mul_of_nonneg_left (add_le_add h.bound k.bound) zero_le_two
  filter_upwards [hp] with V hv
  have hu := sum_le_sum (s := univ) fun j _ => dualSq_add (V j) (C V j) (F V j)
  rw [← mul_sum,sum_add_distrib] at hu
  simp only [expense,Pi.add_apply,dualCost]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (inverseCube_nonneg _))
    (Real.rpow_nonneg hv _)).trans_eq (by ring)

end FengWangKac.Sharp.DualFlux
