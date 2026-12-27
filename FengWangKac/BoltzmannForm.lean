import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Implicit steps for a bounded nonnegative symmetric operator

The sign convention is A = -L. The variational estimates below are
independent of the norm of A.
-/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded generator with its dissipative sign reversed. -/
structure Form (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  op : E →L[ℝ] E
  symm : ∀ x y, ⟪op x,y⟫_ℝ = ⟪x,op y⟫_ℝ
  pos : ∀ x, 0 ≤ ⟪op x,x⟫_ℝ

namespace Form

variable {A B : Form E} {x y : E} {h s t : ℝ}

def energy (A : Form E) (x : E) := ⟪A.op x,x⟫_ℝ

theorem nonneg (A : Form E) (x) : 0 ≤ A.energy x := A.pos x

theorem cross (A : Form E) (x y : E) : ⟪A.op x,y⟫_ℝ = ⟪A.op y,x⟫_ℝ :=
  (A.symm x y).trans (real_inner_comm _ _)

theorem energy_sub (A : Form E) (x y : E) :
    A.energy (x-y) = A.energy x - 2 * ⟪A.op y,x⟫_ℝ + A.energy y := by
  rw [energy,map_sub,inner_sub_left,inner_sub_right,inner_sub_right,A.cross x y]
  unfold energy
  ring

theorem tangent (A : Form E) (x y : E) :
    2 * ⟪A.op x,y-x⟫_ℝ ≤ A.energy y - A.energy x := by
  have h := A.nonneg (y-x)
  rw [energy_sub] at h
  rw [inner_sub_right]
  unfold energy at *
  linarith only [h]

def shifted (A : Form E) (h : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + h • A.op

def bilinear (A : Form E) (h : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).comp (A.shifted h)

theorem coercive (A : Form E) (hh : 0 ≤ h) : IsCoercive (A.bilinear h) := by
  refine ⟨1,zero_lt_one,fun x => ?_⟩
  change 1 * ‖x‖ * ‖x‖ ≤ ⟪x + h • A.op x,x⟫_ℝ
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,one_mul,sq]
  exact le_add_of_nonneg_right (mul_nonneg hh (A.pos x))

variable [CompleteSpace E]

def resolvent (A : Form E) (hh : 0 ≤ h) : E →L[ℝ] E :=
  (A.coercive hh).continuousLinearEquivOfBilin.symm.toContinuousLinearMap

theorem step_eq (A : Form E) (hh : 0 ≤ h) (x : E) :
    A.resolvent hh x + h • A.op (A.resolvent hh x) = x := by
  let T := (A.coercive hh).continuousLinearEquivOfBilin
  have he : A.shifted h (T.symm x) = T (T.symm x) :=
    (A.coercive hh).unique_continuousLinearEquivOfBilin fun _ => rfl
  exact he.trans (T.apply_symm_apply x)

theorem step_norm (A : Form E) (hh : 0 ≤ h) (x : E) : ‖A.resolvent hh x‖ ≤ ‖x‖ := by
  let y := A.resolvent hh x
  have he : ⟪y + h • A.op y,y⟫_ℝ = ⟪x,y⟫_ℝ := congrArg (fun w => ⟪w,y⟫_ℝ) (A.step_eq hh x)
  rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left] at he
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm x y)
  change ‖y‖ ≤ ‖x‖
  by_contra! hl
  have hy := (norm_nonneg x).trans_lt hl
  nlinarith only [he,hb,mul_nonneg hh (A.pos y),mul_lt_mul_of_pos_right hl hy]

theorem step_contraction (A : Form E) (hh : 0 ≤ h) (x y : E) :
    ‖A.resolvent hh x - A.resolvent hh y‖ ≤ ‖x-y‖ := by
  rw [← map_sub]
  exact A.step_norm hh _

end Form
end FengWangKac.Boltzmann
