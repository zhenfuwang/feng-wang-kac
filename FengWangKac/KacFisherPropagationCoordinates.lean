import FengWangKac.KacFisherPropagationWeak
import FengWangKac.KacAngularGenerator

/-!
# Replacing one relative velocity in configuration space

The center and all uninvolved velocities are held fixed. The choice
of background configuration is redundant along a slice, allowing
the smooth resolvent to use an unconstrained parameter space.
-/

noncomputable section
open Finset Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {i j : Fin N}

def spread (i j : Fin N) : Velocity →L[ℝ] Configuration N := injectionAt i - injectionAt j

def parallel (i j : Fin N) : Velocity →L[ℝ] Configuration N := injectionAt i + injectionAt j

def relative (i j : Fin N) : Configuration N →L[ℝ] Velocity :=
  (2:ℝ)⁻¹ • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Velocity) i) -
    ContinuousLinearMap.proj j)

def replacePair (i j : Fin N) (V : Configuration N) (r : Velocity) :=
  V + spread i j (r - relative i j V)

def slice (i j : Fin N) (F : Configuration N → ℝ) (V : Configuration N) (r : Velocity) :=
  F (replacePair i j V r)

theorem relative_eq (i j : Fin N) (V : Configuration N) :
    relative i j V = (2:ℝ)⁻¹ • (V i - V j) := rfl

theorem injection_apply (a b : Fin N) (v : Velocity) :
    injectionAt a v b = if b = a then v else 0 := by
  by_cases h : b = a
  · subst b
    simp [injectionAt]
  · simp [injectionAt,h]

theorem relative_spread (hij : i ≠ j) (r : Velocity) :
    relative i j (spread i j r) = r := by
  simp only [relative_eq,spread,ContinuousLinearMap.sub_apply,Pi.sub_apply,
    injection_apply,if_pos,if_neg hij,if_neg hij.symm]
  module

theorem relative_parallel (hij : i ≠ j) (r : Velocity) :
    relative i j (parallel i j r) = 0 := by
  simp [relative_eq,parallel,injection_apply,hij,hij.symm]

theorem relative_other {k : Fin N} (hi : k ≠ i) (hj : k ≠ j) (r : Velocity) :
    relative i j (injectionAt k r) = 0 := by
  simp [relative_eq,injection_apply,hi.symm,hj.symm]

theorem replacePair_smooth (i j : Fin N) :
    ContDiff ℝ ∞ (Function.uncurry (replacePair i j)) :=
  contDiff_fst.add ((spread i j).contDiff.comp
    (contDiff_snd.sub ((relative i j).contDiff.comp contDiff_fst)))

theorem replacePair_self (i j : Fin N) (V : Configuration N) :
    replacePair i j V (relative i j V) = V := by simp [replacePair]

theorem relative_replacePair (hij : i ≠ j) (V : Configuration N) (r : Velocity) :
    relative i j (replacePair i j V r) = r := by
  rw [replacePair,map_add,relative_spread hij,add_sub_cancel]

theorem replacePair_twice (hij : i ≠ j) (V : Configuration N) (r z : Velocity) :
    replacePair i j (replacePair i j V r) z = replacePair i j V z := by
  rw [replacePair,relative_replacePair hij,replacePair,
    replacePair,add_assoc,← map_add]
  congr 2
  abel

theorem replacePair_move (i j : Fin N) (V W : Configuration N) (r : Velocity)
    (hz : relative i j W = 0) :
    replacePair i j (V + W) r = replacePair i j V r + W := by
  simp only [replacePair,map_add,hz,add_zero]
  abel

theorem replacePair_left (hij : i ≠ j) (V : Configuration N) (r : Velocity) :
    replacePair i j V r i = V i + (r - relative i j V) := by
  simp [replacePair,spread,injection_apply,hij]

theorem replacePair_right (hij : i ≠ j) (V : Configuration N) (r : Velocity) :
    replacePair i j V r j = V j - (r - relative i j V) := by
  simp [replacePair,spread,injection_apply,hij.symm,sub_eq_add_neg]

theorem replacePair_other {k : Fin N} (hi : k ≠ i) (hj : k ≠ j) (V : Configuration N)
    (r : Velocity) : replacePair i j V r k = V k := by
  simp [replacePair,spread,injection_apply,hi,hj]

theorem replacePair_reflect (hij : i ≠ j) (V : Configuration N) (r : Velocity) :
    replacePair i j V (-r) = replacePair i j V r ∘ Equiv.swap i j := by
  funext k
  by_cases hi : k = i
  · subst k
    rw [Function.comp_apply,Equiv.swap_apply_left,replacePair_left hij,replacePair_right hij,
      relative_eq]
    module
  by_cases hj : k = j
  · subst k
    rw [Function.comp_apply,Equiv.swap_apply_right,replacePair_left hij,replacePair_right hij,
      relative_eq]
    module
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hi hj,
    replacePair_other hi hj,replacePair_other hi hj]

theorem slice_smooth {F : Configuration N → ℝ} (hf : ContDiff ℝ ∞ F) (i j : Fin N) :
    ContDiff ℝ ∞ (Function.uncurry (slice i j F)) :=
  hf.comp (replacePair_smooth i j)

theorem slice_regular {F : Configuration N → ℝ} (hf : ContDiff ℝ ∞ F) (i j : Fin N)
    (V : Configuration N) : ContDiff ℝ ∞ (slice i j F V) :=
  (slice_smooth hf i j).comp ((contDiff_const (c := V)).prodMk contDiff_id)

end FengWangKac.KacFisherPropagation
