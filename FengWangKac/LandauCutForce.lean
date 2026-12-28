import FengWangKac.LandauCutLimitFloor

/-! # A continuous stopped right-hand side with a common time majorant -/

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

namespace Family
variable {F : Family a B T f} {times : ℕ → ℝ}

def force (F : Family a B T f) (n : ℕ) (t : ℝ) :=
  rhs (SmoothProfile.radius (F.index n)) (extent (F.index n)) (F.frozen n t)

theorem force_continuous (F : Family a B T f) (n : ℕ) (x : Velocity) :
    Continuous (fun t => F.force n t x) :=
  ((F.solves n).rhs_spatial.time x).comp_continuous
    (f := F.clock n) (by unfold clock; fun_prop) (F.clock_mem n)

theorem Uniform.force_bound (h : Uniform F K L C) (n : ℕ) (t : ℝ) (x : Velocity) :
    ‖F.force n t x‖ ≤ speed K C := by
  rw [Real.norm_eq_abs]
  exact speed_bound (h.bounds (F.clock_mem n t)) (h.first _ _ (F.clock_mem n t))
    h.first_pos _ _

theorem Uniform.damped (h : Uniform F K L C) (n : ℕ) (t : ℝ) (x : Velocity) :
    Bounded (damp (SmoothProfile.radius (F.index n)) (F.frozen n t) x) K := by
  intro w
  obtain ⟨h₁,h₂⟩ := damping_range (F.solves n).core (x-w)
  rw [damp,abs_mul,abs_of_nonneg h₁]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans
    ((h.decay n _ (F.clock_mem n t)).bounded (by decide) w)

theorem integral (F : Family a B T f) (ht : t ∈ Icc 0 (F.stop n)) (x : Velocity) :
    F.frozen n t x = F.flow n 0 x + ∫ r in (0:ℝ)..t, F.force n r x := by
  rw [F.frozen_eq ht,(F.solves n).integral t ht x,(F.solves n).initial]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hi : r ∈ Icc 0 (F.stop n) := uIcc_subset_Icc
    (left_mem_Icc.mpr (F.solves n).time.1.le) ht hr
  rw [force,F.frozen_eq hi]

end Family

end Cut

end Landau

end FengWangKac
