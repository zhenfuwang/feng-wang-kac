import FengWangKac.BoltzmannDecayTime

/-! # A common estimate for the equation and both difference orders -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def jetCost (k : ℕ) (L : ℝ) := L * 2^(2*k) * 2^(2*k)

def budget (k : ℕ) (b : Angular) (γ L : ℝ) :=
  max (jetCost k L * jetCost k L * price k b γ)
    (max (2 * L * L * unitCost k ^ 6 * price k b γ)
      (4 * L * L * unitCost k ^ 8 * price k b γ))

theorem budget_nonneg (k : ℕ) (b : Angular) (γ L : ℝ) : 0 ≤ budget k b γ L :=
  (mul_nonneg (mul_self_nonneg _) (price_nonneg _ _ _)).trans (le_max_left _ _)

theorem Jet.rhs (hf : Jet (2*k) 4 f L) (hb : b.Folded) (hγ : VerySoft γ)
    (hk : 4 ≤ k) (v : Velocity) :
    |collision (full b γ) f f v| ≤ budget k b γ L * tail k v := by
  have hh := hf.lower.lower.second
  exact (hh.collision_bound hh hb hγ (fun _ => le_rfl) hk v).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (tail_pos _ _).le)

theorem Jet.rhs_first (hf : Jet (2*k) 4 f L) (hb : b.Folded) (hγ : VerySoft γ)
    (hk : 4 ≤ k) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    |inc x (collision (full b γ) f f) v| ≤ budget k b γ L * tail k v * ‖x‖ :=
  (hf.lower.first_collision hf.lower hb hγ hk hx v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (tail_pos _ _).le) (norm_nonneg _))

theorem Jet.rhs_mixed (hf : Jet (2*k) 4 f L) (hb : b.Folded) (hγ : VerySoft γ)
    (hk : 4 ≤ k) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (v : Velocity) :
    |inc y (inc x (collision (full b γ) f f)) v| ≤
      budget k b γ L * tail k v * ‖x‖ * ‖y‖ :=
  (hf.mixed_collision hf hb hγ hk hx hy v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (tail_pos _ _).le)
        (norm_nonneg _)) (norm_nonneg _))

end Decay

end FengWangKac.Boltzmann
