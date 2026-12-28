import FengWangKac.LandauCutInitialAverage

/-! # Gaussian lower bounds stable under averaging on the unit ball -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def lowerMass (a : InitialBounds) :=
  exp (-log maxwellianScale - 3 / 2 - 8*a.L₁) * exp (-(4*a.L₁))

theorem lowerMass_pos (a : InitialBounds) : 0 < lowerMass a := by
  unfold lowerMass
  positivity

theorem initial_floor (hf : InitialDensity a f) (hy : ‖y-x‖ ≤ 1) :
    lowerMass a * exp (-(4*a.L₁)*‖x‖^2) ≤ f y := by
  have hh : ‖y‖ ≤ ‖x‖+1 := by
    exact (norm_le_norm_sub_add y x).trans (by linarith)
  have hb : ‖y‖^2 ≤ 2*(1+‖x‖^2) := by
    nlinarith [sq_nonneg (‖x‖-1),norm_nonneg y]
  refine le_trans ?_ (hf.gaussian_lower y)
  rw [lowerMass,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb a.gradient_pos.le]))
    (exp_pos _).le

theorem average_range (hf : InitialDensity a f) (n : ℕ) (x : Velocity) :
    SmoothProfile.average n f x ∈ Icc (lowerMass a * exp (-(4*a.L₁)*‖x‖^2)) a.L₀ := by
  refine SmoothProfile.average_bounds hf.continuous n x ?_
  intro y hy
  exact ⟨initial_floor hf ((SmoothProfile.shift_le n x y hy).trans (SmoothProfile.radius_le n)),
    (le_abs_self _).trans (hf.bounded _)⟩

end Cut

end Landau

end FengWangKac
