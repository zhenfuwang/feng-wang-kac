import FengWangKac.BoltzmannLocalData

/-! # Uniform positivity and third derivatives throughout the regularized time grid -/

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

structure Controlled (t : ℝ) (h : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ 3 h
  lower : ∀ v, 2*D.m - t*D.speedBound ≤ h v
  energy : ∀ v, jetEnergy h v ≤ D.R + t*D.growthBound

theorem initial_control : D.Controlled 0 f :=
  ⟨D.smooth,by simpa using D.lower,by simpa using D.initial⟩

theorem cubic (ht : t ≤ D.T) (he : D.Controlled t h) : Cubic h D.m D.L := by
  refine ⟨D.floor_pos,D.one,?_,he.smooth,?_⟩
  · intro v
    have hm : D.T * D.speedBound ≤ D.m := D.loss
    linarith only [he.lower v,hm,mul_le_mul_of_nonneg_right ht D.speed_nonneg]
  intro I hi v
  have hg : D.R + D.T * D.growthBound ≤ D.L^2 := D.growth
  have hL := zero_le_one.trans D.one
  refine (jetEnergy_component h hi v).trans ?_
  exact (Real.sqrt_le_iff.mpr ⟨hL,(he.energy v).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right ht D.growth_pos.le)).trans hg)⟩)

theorem finite_angles (hε : 0 < ε) : IsFiniteMeasure (D.angles ε) := D.power.finite hε

theorem angles_le (hε : 0 < ε) : D.angles ε ≤ angleMeasure b :=
  regularAngles_le D.power.exponent.1 hε b D.θ

theorem collision_bound (hε : 0 < ε) (hc : Cubic h D.m D.L) (v : Velocity) :
    |regularCollision (D.angles ε) γ a h v| ≤ D.speedBound := by
  haveI := D.finite_angles hε
  exact regularCollision_bound D.power.folded (D.angles_le hε) D.soft D.gaussian hc v

theorem step_control (hε : ε ∈ Ioc (0:ℝ) 1) (ht : t ≤ D.T) (he : D.Controlled t h) :
    D.Controlled (t+D.stepSize ε) (forwardStep (D.angles ε) γ a (D.stepSize ε) h) := by
  haveI := D.finite_angles hε.1
  have hc := D.cubic ht he
  have hd := D.step_pos hε.1
  refine ⟨he.smooth.add (contDiff_const.mul (regularCollision_smooth D.soft D.gaussian hc)),?_,?_⟩
  · intro v
    have hu := mul_le_mul_of_nonneg_left (abs_le.mp (D.collision_bound hε.1 hc v)).1 hd.le
    unfold forwardStep
    linarith only [he.lower v,hu]
  intro v
  exact (D.power.step_energy hε D.soft D.gaussian hc he.energy hd.le (min_le_right _ _) v).trans_eq
    (by unfold growthBound; ring)

theorem grid_control (hε : ε ∈ Ioc (0:ℝ) 1) (ht : n * D.stepSize ε ≤ D.T) :
    D.Controlled (n * D.stepSize ε) (D.grid ε n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,grid_zero]
    exact D.initial_control
  | succ n ih =>
    have hd := D.step_pos hε.1
    rw [Nat.cast_succ,add_mul,one_mul] at ht ⊢
    have hu : n * D.stepSize ε ≤ D.T := by linarith
    rw [grid_succ]
    exact D.step_control hε hu (ih hu)

theorem grid_cubic (hε : ε ∈ Ioc (0:ℝ) 1) (ht : n * D.stepSize ε ≤ D.T) :
    Cubic (D.grid ε n) D.m D.L :=
  D.cubic ht (D.grid_control hε ht)

end LocalData

end FengWangKac.Boltzmann
