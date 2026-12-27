import FengWangKac.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Elastic collisions in three dimensions

The relative vector has full length. The center of mass uses equal masses.
The outgoing parameter is a point on the unit sphere with surface measure.
The reconstruction formula includes the zero relative velocity case.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

abbrev Pair := Velocity × Velocity
abbrev Direction := Metric.sphere (0 : Velocity) 1
abbrev Radius := Ioi (0 : ℝ)

abbrev surface : Measure Direction := (volume : Measure Velocity).toSphere
abbrev radial : Measure Radius := Measure.volumeIoiPow 2

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

@[simp] theorem unit_norm (σ : Direction) : ‖(σ : Velocity)‖ = 1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using σ.property

def center (p : Pair) := (2:ℝ)⁻¹ • (p.1 + p.2)
def relative (p : Pair) := p.1 - p.2
def speed (p : Pair) := ‖relative p‖

def assemble (u z : Velocity) : Pair := (u + (2:ℝ)⁻¹ • z, u - (2:ℝ)⁻¹ • z)

def outgoing (p : Pair) (σ : Direction) := assemble (center p) (speed p • (σ : Velocity))

theorem continuous_center : Continuous center := by unfold center; fun_prop
theorem continuous_relative : Continuous relative := by unfold relative; fun_prop
theorem continuous_speed : Continuous speed := continuous_relative.norm

theorem continuous_assemble : Continuous (Function.uncurry assemble) := by
  unfold Function.uncurry assemble
  fun_prop

theorem continuous_outgoing : Continuous (Function.uncurry outgoing) :=
  continuous_assemble.comp ((continuous_center.comp continuous_fst).prodMk
    ((continuous_speed.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)))

@[simp] theorem center_assemble (u z : Velocity) : center (assemble u z) = u := by
  simp only [center,assemble]
  module

@[simp] theorem relative_assemble (u z : Velocity) : relative (assemble u z) = z := by
  simp only [relative,assemble]
  module

@[simp] theorem assemble_pair (p : Pair) : assemble (center p) (relative p) = p := by
  ext1 <;> simp only [assemble,center,relative] <;> module

@[simp] theorem center_outgoing (p : Pair) (σ : Direction) :
    center (outgoing p σ) = center p := center_assemble _ _

@[simp] theorem relative_outgoing (p : Pair) (σ : Direction) :
    relative (outgoing p σ) = speed p • (σ : Velocity) := relative_assemble _ _

theorem speed_nonneg (p : Pair) : 0 ≤ speed p := norm_nonneg _

@[simp] theorem speed_outgoing (p : Pair) (σ : Direction) :
    speed (outgoing p σ) = speed p := by
  rw [speed,relative_outgoing,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (speed_nonneg _)]

theorem unchanged (h : p.1 = p.2) (σ : Direction) : outgoing p σ = p := by
  have hz : relative p = 0 := sub_eq_zero.mpr h
  rw [outgoing,speed,hz,norm_zero,zero_smul,← hz,assemble_pair]

theorem momentum (p : Pair) (σ : Direction) :
    (outgoing p σ).1 + (outgoing p σ).2 = p.1 + p.2 := by
  simp only [outgoing,assemble,center]
  module

def energy (p : Pair) := ‖p.1‖^2 + ‖p.2‖^2

theorem energy_eq (p : Pair) : energy p = 2 * ‖center p‖^2 + speed p ^ 2 / 2 := by
  rw [energy,center,norm_smul,Real.norm_of_nonneg (by norm_num),speed,relative,
    mul_pow,norm_add_sq_real,norm_sub_sq_real]
  ring

@[simp] theorem energy_outgoing (p : Pair) (σ : Direction) : energy (outgoing p σ) = energy p := by
  rw [energy_eq,center_outgoing,speed_outgoing,← energy_eq]

end FengWangKac.Boltzmann
