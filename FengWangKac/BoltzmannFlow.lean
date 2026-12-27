import FengWangKac.BoltzmannResolvent
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The evolution of a bounded symmetric form and its two energy identities -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}

def flow (A : Form E) (t : ℝ) : E →L[ℝ] E := NormedSpace.exp ℝ (t • (-A.op))

omit [CompleteSpace E] in
@[simp] theorem flow_zero (A : Form E) (x : E) : A.flow 0 x = x := by
  rw [flow,zero_smul,NormedSpace.exp_zero]
  rfl

theorem derivative (A : Form E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => A.flow s x) (-A.op (A.flow t x)) t := by
  have hd := (hasDerivAt_exp_smul_const' (-A.op) t).clm_apply (hasDerivAt_const t x)
  simpa only [flow,map_zero,add_zero,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.neg_apply] using hd

theorem continuous (A : Form E) (x : E) : Continuous (fun t => A.flow t x) :=
  continuous_iff_continuousAt.mpr fun t => (A.derivative x t).continuousAt

theorem commute (A : Form E) (t : ℝ) (x : E) :
    A.flow t (A.op x) = A.op (A.flow t x) := by
  have hd := (hasDerivAt_exp_smul_const (-A.op) t).clm_apply (hasDerivAt_const t x)
  have hd' : HasDerivAt (fun s => A.flow s x) (-A.flow t (A.op x)) t := by
    simpa only [flow,map_zero,add_zero,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.neg_apply,map_neg] using hd
  exact neg_injective (hd'.unique (A.derivative x t))

theorem norm_derivative (A : Form E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => ‖A.flow s x‖^2) (-2 * A.energy (A.flow t x)) t := by
  have hd := (A.derivative x t).norm_sq
  rw [inner_neg_right,real_inner_comm,← neg_mul_eq_mul_neg] at hd
  simpa only [energy,neg_mul] using hd

theorem energy_derivative (A : Form E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => A.energy (A.flow s x)) (-2 * ‖A.op (A.flow t x)‖^2) t := by
  have hd := (A.op.hasFDerivAt.comp_hasDerivAt t (A.derivative x t)).inner ℝ
    (A.derivative x t)
  simp only [Function.comp_apply,map_neg,inner_neg_right,inner_neg_left,
    A.symm (A.op (A.flow t x)) (A.flow t x),real_inner_self_eq_norm_sq] at hd
  rw [show -2 * ‖A.op (A.flow t x)‖^2 =
      -‖A.op (A.flow t x)‖^2 + -‖A.op (A.flow t x)‖^2 by ring]
  exact hd

theorem norm_decay (A : Form E) (x : E) : Antitone (fun t => ‖A.flow t x‖^2) := by
  apply antitone_of_deriv_nonpos (fun t => (A.norm_derivative x t).differentiableAt)
  intro t
  rw [(A.norm_derivative x t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (A.nonneg _)

theorem energy_decay (A : Form E) (x : E) : Antitone (fun t => A.energy (A.flow t x)) := by
  apply antitone_of_deriv_nonpos (fun t => (A.energy_derivative x t).differentiableAt)
  intro t
  rw [(A.energy_derivative x t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

theorem contraction (A : Form E) (ht : 0 ≤ t) (x : E) : ‖A.flow t x‖ ≤ ‖x‖ := by
  have hh := A.norm_decay x ht
  simp only [A.flow_zero] at hh
  exact le_of_sq_le_sq hh (norm_nonneg _)

end Form
end FengWangKac.Boltzmann
