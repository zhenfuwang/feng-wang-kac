import FengWangKac.LandauWalkSpeed

/-! # The time-integrated equation up to a last-cell error -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {Z : Limit 𝓜 B T f}

namespace Mesh

variable (p : Mesh 𝓜 B T f)

theorem integral_nodes (x : Velocity) (hn : n ≤ p.length) :
    p.u n x = f x + ∫ t in (0:ℝ)..n*p.dt, p.speed x t := by
  induction n with
  | zero => simp [p.initial]
  | succ n ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (p.speed_integrable x 0 (n*p.dt))
      (p.speed_integrable x _ _),p.cell hn,← add_assoc,← ih (Nat.le_of_succ_le hn)]
    ring

theorem integral_error (ht : 0 ≤ t) (hs : t ≤ p.stop) (x : Velocity)
    (hc : 0 ≤ C) (hb : ∀ r, |p.speed x r| ≤ C) :
    |p.curve t x - (f x + ∫ r in (0:ℝ)..t, p.speed x r)| ≤ C*p.dt := by
  have he := p.stamp_le ht
  have hu : p.curve t x = f x + ∫ r in (0:ℝ)..p.stamp t, p.speed x r :=
    p.integral_nodes x (p.index_le t)
  rw [hu,← intervalIntegral.integral_add_adjacent_intervals
    (p.speed_integrable x 0 (p.stamp t)) (p.speed_integrable x _ t),
    add_sub_add_left_eq_sub,sub_add_cancel_left,abs_neg,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C)
    (fun r _ => (Real.norm_eq_abs _).trans_le (hb r))).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr he)]
  exact mul_le_mul_of_nonneg_left (by linarith [p.gap hs]) hc

end Mesh

end Walk

end Landau

end FengWangKac
