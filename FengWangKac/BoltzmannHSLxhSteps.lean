import FengWangKac.BoltzmannHSLwzDeFinetti
import Mathlib.Analysis.Convolution

/-! # Step controls for projected kinetic equations -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

/-- Finite step controls. There is no topological requirement on the control
space. We only use expectations on it at individual fixed times. -/
inductive Steps {H : Type} : (ℝ → H) → Prop
  | constant (h : H) : Steps (fun _ => h)
  | prepend (u : H) (s : ℝ) {a : ℝ → H} (h : Steps a) :
      Steps (fun x => if x ≤ s then u else a x)

variable {a : ℝ → H}

omit [NormedSpace ℝ E] in
theorem Steps.strong (ha : Steps a) (g : H → E) : StronglyMeasurable (fun x => g (a x)) := by
  induction ha with
  | constant => exact stronglyMeasurable_const
  | prepend u s h ih =>
    simp only [apply_ite g]
    exact StronglyMeasurable.ite measurableSet_Iic stronglyMeasurable_const ih

omit [NormedSpace ℝ E] in
theorem Steps.int (ha : Steps a) (g : H → E) (s t : ℝ) :
    IntervalIntegrable (fun x => g (a x)) volume s t := by
  induction ha with
  | constant => exact intervalIntegrable_const
  | @prepend u r a h ih =>
    have hi : IntervalIntegrable (fun _ : ℝ => g u) volume s t := intervalIntegrable_const
    rw [intervalIntegrable_iff] at hi ih ⊢
    have hr := hi.indicator (t := Iic r) measurableSet_Iic
    have hr' := ih.indicator (t := (Iic r)ᶜ) measurableSet_Iic.compl
    refine (hr.add hr').congr (.of_forall fun x => ?_)
    by_cases hx : x ≤ r <;> simp [hx,indicator,← not_le]

/-- A finite list of observables, its weak drift, and a nonnegative
compactness cost. The drift is pointwise sublinear in that cost. -/
structure Coordinates (H E : Type) [NormedAddCommGroup E] where
  obs : H → E
  drift : H → E
  cost : H → ℝ
  nonneg : ∀ h, 0 ≤ cost h
  bound : ∃ C, 0 ≤ C ∧ ∀ h, ‖obs h‖ ≤ C
  sublinear : ∀ ε : ℝ, 0 < ε → ∃ K, 0 ≤ K ∧ ∀ h, ‖drift h‖ ≤ K + ε * cost h

variable {A : Coordinates H E}

def Coordinates.path (A : Coordinates H E) (a : ℝ → H) (s : ℝ) (z : E) (t : ℝ) :=
  z + ∫ r in s..t, A.drift (a r)

def Coordinates.error (A : Coordinates H E) (a : ℝ → H) (s : ℝ) (z : E) (t : ℝ) :=
  min 1 ‖A.path a s z t - A.obs (a t)‖

theorem Coordinates.path_cont (A : Coordinates H E) (ha : Steps a) (s : ℝ) (z : E) :
    Continuous (A.path a s z) := by
  refine continuous_const.add ?_
  exact intervalIntegral.continuous_primitive (fun _ _ => ha.int A.drift _ _) s

theorem Coordinates.error_int (A : Coordinates H E) (ha : Steps a) (s : ℝ) (z : E) (t u : ℝ) :
    IntervalIntegrable (A.error a s z) volume t u := by
  have hi := (A.path_cont ha s z).intervalIntegrable t u (μ := volume)
  have hr := (hi.sub (ha.int A.obs t u)).norm
  have hc : IntervalIntegrable (fun _ => (1:ℝ)) volume t u := intervalIntegrable_const
  rw [intervalIntegrable_iff] at hc hr ⊢
  exact hc.inf hr

theorem Coordinates.error_pos (A : Coordinates H E) (a : ℝ → H) (s : ℝ) (z : E) (t : ℝ) :
    0 ≤ A.error a s z t := le_min zero_le_one (norm_nonneg _)

theorem Coordinates.error_le (A : Coordinates H E) (a : ℝ → H) (s : ℝ) (z y : E) (t : ℝ) :
    A.error a s z t ≤ A.error a s y t + ‖z-y‖ := by
  unfold error
  rcases le_total 1 ‖A.path a s y t - A.obs (a t)‖ with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  rw [min_eq_right h]
  refine (min_le_right _ _).trans ?_
  convert norm_add_le (A.path a s y t - A.obs (a t)) (z-y) using 2
  unfold path
  abel

end Transport
end FengWangKac.Boltzmann
