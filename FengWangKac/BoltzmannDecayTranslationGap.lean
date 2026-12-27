import FengWangKac.BoltzmannDecayBilinear

/-! # Translation differences of the full noncutoff equation -/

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

theorem Jet.enlarge (h : Jet k m f L) : Jet k m f (L*2^k) :=
  h.mono (le_mul_of_one_le_right h.nonneg (one_le_pow₀ (by norm_num)))

theorem Jet.product_rule (hf : Jet (2*k) 3 f L) (hg : Jet (2*k) 3 g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    inc x (collision (full b γ) f g) v =
      collision (full b γ) (inc x f) (translate x g) v +
      collision (full b γ) f (inc x g) v := by
  rw [inc,slide_collision]
  exact collision_sub hb hγ (fun _ => le_rfl) hk
    (hf.lower.shifted hx).second hf.lower.second
    (hg.lower.shifted hx).second hg.lower.second
    (hf.difference hx).second (hg.difference hx).second v

def unitCost (k : ℕ) : ℝ := 2^(2*k)

theorem unitCost_one (k : ℕ) : 1 ≤ unitCost k := one_le_pow₀ (by norm_num)

theorem Jet.first_collision (hf : Jet (2*k) 3 f L) (hg : Jet (2*k) 3 g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    |inc x (collision (full b γ) f g) v| ≤
      2 * L * M * unitCost k ^ 6 * price k b γ * tail k v * ‖x‖ := by
  rw [hf.product_rule hg hb hγ hk hx]
  have h₁ := (hf.difference hx).second.collision_bound
    (hg.lower.shifted hx).second hb hγ (fun _ => le_rfl) hk v
  have h₂ := hf.lower.enlarge.second.collision_bound
    (hg.difference hx).second hb hγ (fun _ => le_rfl) hk v
  exact (abs_sum h₁ h₂).trans_eq (by unfold unitCost; ring)

theorem Jet.mixed_collision (hf : Jet (2*k) 4 f L) (hg : Jet (2*k) 4 g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (v : Velocity) :
    |inc y (inc x (collision (full b γ) f g)) v| ≤
      4 * L * M * unitCost k ^ 8 * price k b γ * tail k v * ‖x‖ * ‖y‖ := by
  have h₁ := (hf.difference hx).first_collision (hg.lower.shifted hx) hb hγ hk hy v
  have h₂ := hf.lower.enlarge.first_collision (hg.difference hx) hb hγ hk hy v
  rw [inc,hf.lower.product_rule hg.lower hb hγ hk hx,
    hf.lower.product_rule hg.lower hb hγ hk hx,add_sub_add_comm]
  exact (abs_sum h₁ h₂).trans_eq (by unfold unitCost; ring)

end Decay

end FengWangKac.Boltzmann
