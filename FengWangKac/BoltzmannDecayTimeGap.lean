import FengWangKac.BoltzmannDecayBudget

/-! # Lipschitz continuity in time of the solution and its mixed velocity differences -/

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

theorem inc_sub (x : Velocity) (f g : Velocity → ℝ) :
    inc x (f-g) = inc x f - inc x g := by
  funext v
  simp only [inc,Pi.sub_apply]
  ring

theorem ClassicalFlow.gap (h : ClassicalFlow b γ u T L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) :
    Second 12 (u t - u s) (budget 12 b γ L * |t-s|) := by
  have hr (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : Jet (2*12) 4 (u r) L := h.smooth r hr
  have hk : 4 ≤ 12 := by decide
  refine ⟨(h.smooth _ ht).continuous.sub (h.smooth _ hs).continuous,?_,?_,?_⟩
  · intro v
    have he := time_bound hs ht (fun r hr => h.equation r hr v)
      (fun r hr' => (hr r hr').rhs hb hγ hk v)
    exact he.trans_eq (mul_right_comm _ _ _)
  · intro x hx v
    rw [inc_sub,Pi.sub_apply]
    have he := time_bound hs ht (fun _ hr' => h.first hr' x v)
      (fun r hr' => (hr r hr').rhs_first hb hγ hk hx v)
    exact he.trans_eq (by ring)
  intro x y hx hy v
  rw [inc_sub,inc_sub,Pi.sub_apply]
  have he := time_bound hs ht (fun _ hr' => h.mixed hr' x y v)
    (fun r hr' => (hr r hr').rhs_mixed hb hγ hk hx hy v)
  exact he.trans_eq (by ring)

theorem ClassicalFlow.second (h : ClassicalFlow b γ u T L) (ht : t ∈ Icc (0:ℝ) T) :
    Second (2*6) (u t) (jetCost 12 L) :=
  (h.smooth _ ht).lower.lower.second.lower (by decide)

def variationCost (b : Angular) (γ L : ℝ) :=
  2 * jetCost 12 L * budget 12 b γ L * price 6 b γ

theorem variationCost_nonneg (b : Angular) (γ : ℝ) (hL : 0 ≤ L) :
    0 ≤ variationCost b γ L :=
  mul_nonneg (mul_nonneg (mul_nonneg two_pos.le
    (by unfold jetCost; positivity)) (budget_nonneg _ _ _ _)) (price_nonneg _ _ _)

theorem ClassicalFlow.rhs_gap (h : ClassicalFlow b γ u T L) (hb : b.Folded)
    (hγ : VerySoft γ) (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    |collision (full b γ) (u t) (u t) v - collision (full b γ) (u s) (u s) v| ≤
      variationCost b γ L * tail 6 v * |t-s| := by
  refine (collision_gap hb hγ (fun _ => le_rfl) (by decide : 4 ≤ 6)
    (h.second ht) (h.second hs) (h.gap hb hγ hs ht) v).trans_eq ?_
  unfold variationCost
  ring

end Decay

end FengWangKac.Boltzmann
