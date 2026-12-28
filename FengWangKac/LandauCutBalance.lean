import FengWangKac.LandauCutLocalChoice

/-! # Balancing the time derivative against one lower order of dissipation -/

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

theorem Coercive.smoothing (h : Coercive c x S) (hc : 0 < c) (n : ℕ) (f : Velocity → ℝ) :
    c * weight 2 x * orderedSquare (n+1) f x ≤ energy n S f x := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (square_nonneg _ _ _)) (h.energy_le n f)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (bracket_pos x) 3)
    (pow_le_pow_right₀ (bracket_ge_one x) (by decide : 3 ≤ 2*2))) hc.le

def balance (T C c : ℝ) := 2*(1+T*C)/c

theorem balance_pos (ht : 0 < T) (hC : 0 < C) (hc : 0 < c) : 0 < balance T C c := by
  unfold balance
  positivity

theorem balance_absorb (ht : t ∈ Icc 0 T) (hT : 0 < T) (hC : 0 < C) (hc : 0 < c)
    (hα : 0 ≤ α) (hβ : β ≤ α*m) (hm : 0 < m)
    (hY : 0 ≤ Y) (he : c*m*Y ≤ X) :
    β * Y + t * (C*(α*m)*Y) ≤ balance T C c * (α/2*X) := by
  have hD := balance_pos hT hC hc
  have h₁ := mul_le_mul_of_nonneg_right hβ hY
  have h₂ := mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ C*(α*m)*Y by positivity)
  have h₃ := mul_le_mul_of_nonneg_left he (show 0 ≤ balance T C c * (α/2) by positivity)
  have h₄ : balance T C c * (α/2) * (c*m*Y) = α*m*Y + T*(C*(α*m)*Y) := by
    unfold balance
    field_simp
  linarith only [h₁,h₂,h₃,h₄]

end Cut

end Landau

end FengWangKac
