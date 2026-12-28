import FengWangKac.LandauCutBlendEstimate

/-! # Recovering a full spatial derivative on a smaller ball -/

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

theorem gain_square (hr : 0 < r) (hx : ‖x‖ ≤ r) (hd : 0 < d) (hδ : 0 < δ) (ht : δ ≤ t)
    (hh : blend n r d t f x ≤ K*weight (m₀+1+(m₀+1)) x) :
    orderedSquare (n+1) f x ≤ K/δ*weight (m₀+m₀) x := by
  have ha := (bernsteinCutoff_range r x).1
  have hw := weight_pos 2 x
  have h₁ := square_nonneg n f x
  have h₂ := square_nonneg (n+1) f x
  rw [blend,top_inside hr hx,show m₀+1+(m₀+1) = (m₀+m₀)+2 by omega,weight_add] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  apply le_of_mul_le_mul_right _ hw
  calc
    _ = δ * (weight 2 x * orderedSquare (n+1) f x) := by ring
    _ ≤ t * (weight 2 x * orderedSquare (n+1) f x) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ K * (weight (m₀+m₀) x * weight 2 x) :=
      (le_add_of_nonneg_right (by positivity)).trans hh
    _ = _ := by ring

theorem gain (hr : 0 < r) (hd : 0 < d) (hδ : 0 < δ) (ht : δ ≤ t) (hm : 0 < M)
    (hp : LocalDecay (8*r) n (m₀+1) M f)
    (hh : ∀ x, blend n r d t f x ≤ K*weight (m₀+1+(m₀+1)) x) :
    LocalDecay r (n+1) m₀ (M+√(K/δ)) f := by
  intro I hi x hx
  rcases hi.eq_or_lt with hi|hi
  · exact (of_square_bound (gain_square hr hx hd hδ ht (hh x)) hi).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm.le) (weight_pos _ _).le)
  · have h := hp.weaken hm (show r ≤ 8*r by linarith) le_rfl (Nat.le_succ _)
    exact (h I (by omega) x hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sqrt_nonneg _)) (weight_pos _ _).le)

end Cut

end Landau

end FengWangKac
