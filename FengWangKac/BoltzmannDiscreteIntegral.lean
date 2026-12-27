import FengWangKac.BoltzmannTimeGrid

/-! # An exact grid integral and a vanishing time discretization error -/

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

theorem rhs_integrable (hε : ε ∈ Ioc (0:ℝ) 1) (v : Velocity)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    IntervalIntegrable (D.rhs ε v) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  refine (integrable_const D.speedBound).mono'
    (D.rhs_measurable ε v).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]
  exact D.rhs_bound hε v ⟨hs.trans hr.1.le,hr.2.trans ht⟩

theorem integral_step (hε : 0 < ε) (v : Velocity) (n : ℕ) :
    (∫ t in n*D.stepSize ε..(n+1:ℕ)*D.stepSize ε, D.rhs ε v t) =
      D.grid ε (n+1) v - D.grid ε n v := by
  have hd := D.step_pos hε
  have hs : n*D.stepSize ε ≤ (n+1:ℕ)*D.stepSize ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hd.le
  have he : D.rhs ε v =ᵐ[volume.restrict (Ico (n*D.stepSize ε) ((n+1:ℕ)*D.stepSize ε))]
      (fun _ => regularCollision (D.angles ε) γ a (D.grid ε n) v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [rhs,path,D.index_at hε ht]
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc] at he
  rw [intervalIntegral.integral_of_le hs,integral_congr_ae he,
    ← intervalIntegral.integral_of_le hs,intervalIntegral.integral_const,smul_eq_mul,
    grid_succ,forwardStep,Nat.cast_succ]
  ring

theorem integral_grid (hε : ε ∈ Ioc (0:ℝ) 1) (v : Velocity) (ht : n*D.stepSize ε ≤ D.T) :
    D.grid ε n v = f v + ∫ s in (0:ℝ)..n*D.stepSize ε, D.rhs ε v s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := D.step_pos hε.1
    have hs : n*D.stepSize ε ≤ (n+1:ℕ)*D.stepSize ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hd.le
    have hu : 0 ≤ n * D.stepSize ε := by positivity
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (D.rhs_integrable hε v le_rfl hu (hs.trans ht)) (D.rhs_integrable hε v hu hs ht),
      D.integral_step hε.1 v n,← add_assoc,← ih (hs.trans ht)]
    ring

theorem path_error (hε : ε ∈ Ioc (0:ℝ) 1) (v : Velocity) (ht : t ∈ Icc 0 D.T) :
    |D.path ε t v - (f v + ∫ s in (0:ℝ)..t, D.rhs ε v s)| ≤ D.speedBound * ε := by
  have he := D.time_le hε.1 ht.1
  have hn := D.time_nonneg hε.1 t
  have hg : D.path ε t v = f v + ∫ s in (0:ℝ)..D.time ε t, D.rhs ε v s :=
    D.integral_grid hε v (he.trans ht.2)
  rw [hg,← intervalIntegral.integral_add_adjacent_intervals
    (D.rhs_integrable hε v le_rfl hn (he.trans ht.2)) (D.rhs_integrable hε v hn he ht.2),
    add_sub_add_left_eq_sub,sub_add_cancel_left,abs_neg,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D.speedBound) ?_).trans ?_
  · intro s hs
    rw [uIoc_of_le he] at hs
    rw [Real.norm_eq_abs]
    exact D.rhs_bound hε v ⟨hn.trans hs.1.le,hs.2.trans ht.2⟩
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  exact mul_le_mul_of_nonneg_left (by linarith [D.time_gap hε.1 t,D.step_le ε]) D.speed_nonneg

end LocalData

end FengWangKac.Boltzmann
