import FengWangKac.BoltzmannCubicGrid
import Mathlib.MeasureTheory.Function.Floor

/-! # Time selection, velocity continuity and uniform speed of Euler profiles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

namespace LocalData

variable (D : LocalData b γ a f)

def index (ε t : ℝ) := ⌊t / D.stepSize ε⌋₊

def time (ε t : ℝ) := D.index ε t * D.stepSize ε

def path (ε t : ℝ) := D.grid ε (D.index ε t)

def rhs (ε : ℝ) (v : Velocity) (t : ℝ) :=
  regularCollision (D.angles ε) γ a (D.path ε t) v

theorem time_le (hε : 0 < ε) (ht : 0 ≤ t) : D.time ε t ≤ t :=
  (le_div_iff₀ (D.step_pos hε)).mp (Nat.floor_le (div_nonneg ht (D.step_pos hε).le))

theorem time_nonneg (hε : 0 < ε) (t : ℝ) : 0 ≤ D.time ε t :=
  mul_nonneg (Nat.cast_nonneg _) (D.step_pos hε).le

theorem time_gap (hε : 0 < ε) (t : ℝ) : t < D.time ε t + D.stepSize ε := by
  have h := (div_lt_iff₀ (D.step_pos hε)).mp (Nat.lt_floor_add_one (t / D.stepSize ε))
  unfold time index
  linarith only [h]

theorem index_at (hε : 0 < ε) (ht : t ∈ Ico (n * D.stepSize ε) ((n+1:ℕ)*D.stepSize ε)) :
    D.index ε t = n := by
  have h₁ := (le_div_iff₀ (D.step_pos hε)).mpr ht.1
  have h₂ := (div_lt_iff₀ (D.step_pos hε)).mpr ht.2
  exact Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h₁) |>.mpr
    ⟨h₁,by simpa using h₂⟩

theorem path_cubic (hε : ε ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 D.T) :
    Cubic (D.path ε t) D.m D.L :=
  D.grid_cubic hε ((D.time_le hε.1 ht.1).trans ht.2)

@[simp] theorem path_zero (ε : ℝ) : D.path ε 0 = f := by simp [path,index]

theorem index_measurable (ε : ℝ) : Measurable (D.index ε) :=
  Nat.measurable_floor.comp (measurable_id.div_const _)

theorem rhs_measurable (ε : ℝ) (v : Velocity) : Measurable (D.rhs ε v) :=
  (measurable_of_countable (fun n => regularCollision (D.angles ε) γ a (D.grid ε n) v)).comp
    (D.index_measurable ε)

theorem rhs_bound (hε : ε ∈ Ioc (0:ℝ) 1) (v : Velocity) (ht : t ∈ Icc 0 D.T) :
    |D.rhs ε v t| ≤ D.speedBound :=
  D.collision_bound hε.1 (D.path_cubic hε ht) _

theorem path_spatial (hε : ε ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc 0 D.T) (v w : Velocity) :
    |D.path ε t v - D.path ε t w| ≤ 9*D.L*‖v-w‖ :=
  ((D.path_cubic hε ht).first_bound (I := []) (by simp)).increment v w

theorem grid_change (hε : ε ∈ Ioc (0:ℝ) 1) (v : Velocity)
    (hk : k ≤ n) (ht : n * D.stepSize ε ≤ D.T) :
    |D.grid ε n v - D.grid ε k v| ≤ (n * D.stepSize ε - k * D.stepSize ε)*D.speedBound := by
  induction n, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht ⊢
    have hd := D.step_pos hε.1
    have hn' : n * D.stepSize ε ≤ D.T := by linarith
    have he := mul_le_mul_of_nonneg_left
      (D.collision_bound hε.1 (D.grid_cubic hε hn') v) hd.le
    rw [grid_succ,forwardStep,add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hd]
    exact (add_le_add (ih hn') he).trans_eq (by ring)

theorem path_temporal_le (hε : ε ∈ Ioc (0:ℝ) 1) (v : Velocity)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    |D.path ε t v - D.path ε s v| ≤ (|t-s|+ε)*D.speedBound := by
  have he : D.index ε s ≤ D.index ε t :=
    Nat.floor_mono (div_le_div_of_nonneg_right hst (D.step_pos hε.1).le)
  have ht' := D.time_le hε.1 (hs.trans hst)
  refine (D.grid_change hε v he (ht'.trans ht)).trans (mul_le_mul_of_nonneg_right ?_
    D.speed_nonneg)
  change D.time ε t - D.time ε s ≤ _
  linarith only [ht',D.time_gap hε.1 s,D.step_le ε,le_abs_self (t-s)]

theorem path_temporal (hε : ε ∈ Ioc (0:ℝ) 1) (v : Velocity)
    (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) :
    |D.path ε t v - D.path ε s v| ≤ (|t-s|+ε)*D.speedBound := by
  rcases le_total s t with h | h
  · exact D.path_temporal_le hε v hs.1 h ht.2
  rw [abs_sub_comm,abs_sub_comm t]
  exact D.path_temporal_le hε v ht.1 h hs.2

end LocalData

end FengWangKac.Boltzmann
