import FengWangKac.LandauCutSpeed

/-! # Stopping the clock preserves joint Lipschitz bounds -/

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

def clock (F : Family a B T f) (n : ℕ) (t : ℝ) := min (F.stop n) (max t 0)

def frozen (F : Family a B T f) (n : ℕ) (t : ℝ) := F.flow n (F.clock n t)

theorem clock_mem (F : Family a B T f) (n : ℕ) (t : ℝ) : F.clock n t ∈ Icc 0 (F.stop n) :=
  ⟨le_min (F.solves n).time.1.le (le_max_right _ _),min_le_left _ _⟩

theorem clock_eq (F : Family a B T f) (ht : t ∈ Icc 0 (F.stop n)) : F.clock n t = t := by
  rw [clock,max_eq_left ht.1,min_eq_right ht.2]

theorem frozen_eq (F : Family a B T f) (ht : t ∈ Icc 0 (F.stop n)) :
    F.frozen n t = F.flow n t := by rw [frozen,F.clock_eq ht]

theorem frozen_bound (F : Family a B T f) (n : ℕ) (t : ℝ) (x : Velocity) :
    |F.frozen n t x| ≤ B := ((F.solves n).data _ (F.clock_mem n t)).bound _

def modulus (K C : ℝ) := speed K C + 3*K

theorem Uniform.modulus_pos (h : Uniform F K L C) : 0 < modulus K C :=
  add_pos (speed_pos h.size h.first_pos) (mul_pos (by norm_num) h.size)

theorem Uniform.modulus_bound (h : Uniform F K L C) (n : ℕ) (s t : ℝ) (x y : Velocity) :
    |F.frozen n s x - F.frozen n t y| ≤ modulus K C * dist (s,x) (t,y) := by
  have ha := speed_pos h.size h.first_pos
  have hK := h.size
  have ht : |F.frozen n s x - F.frozen n t x| ≤ speed K C * dist s t := by
    rw [Real.dist_eq]
    refine (h.time_bound (F.clock_mem n t) (F.clock_mem n s) x).trans
      (mul_le_mul_of_nonneg_left ?_ ha.le)
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simp) (abs_max_sub_max_le_abs s t 0))
  have hx : |F.frozen n t x - F.frozen n t y| ≤ 3*K*dist x y := by
    rw [dist_eq_norm]
    exact (h.bounds (F.clock_mem n t)).lip ((F.solves n).smooth (F.clock_mem n t))
      (I := []) (by simp) x y
  refine (abs_sub_le _ (F.frozen n t x) _).trans ((add_le_add ht hx).trans ?_)
  rw [Prod.dist_eq,modulus,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end Family

end Cut

end Landau

end FengWangKac
