import FengWangKac.BoltzmannDecayJetShift

/-! # Local finite differences with a polynomial envelope -/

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

/-- Local first and mixed second differences at the same base velocity. -/
structure Second (k : ℕ) (f : Velocity → ℝ) (L : ℝ) : Prop where
  continuous : Continuous f
  value : ∀ v, |f v| ≤ L * tail k v
  first : ∀ {x}, ‖x‖ ≤ 1 → ∀ v, |inc x f v| ≤ L * tail k v * ‖x‖
  second : ∀ {x y}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ v,
    |inc y (inc x f) v| ≤ L * tail k v * ‖x‖ * ‖y‖

theorem Second.nonneg (h : Second k f L) : 0 ≤ L :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.value 0)) (tail_pos k 0)

theorem Second.mono (h : Second k f L) (he : L ≤ M) : Second k f M := by
  have hh (v) := mul_le_mul_of_nonneg_right he (tail_pos k v).le
  exact ⟨h.continuous,fun v => (h.value v).trans (hh v),
    fun hx v => (h.first hx v).trans (mul_le_mul_of_nonneg_right (hh v) (norm_nonneg _)),
    fun hx hy v => (h.second hx hy v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hh v) (norm_nonneg _)) (norm_nonneg _))⟩

theorem Jet.second (h : Jet k 2 f L) : Second k f (L*2^k*2^k) := by
  have hL := h.nonneg
  have h₁ := le_mul_of_one_le_right hL (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))
  have h₂ := le_mul_of_one_le_right (hL.trans h₁)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))
  refine ⟨h.continuous,?_,?_,?_⟩
  · intro v
    rw [← Real.norm_eq_abs]
    exact (h.value v).trans (mul_le_mul_of_nonneg_right (h₁.trans h₂) (tail_pos k v).le)
  · intro x hx v
    rw [← Real.norm_eq_abs]
    refine (h.increment hx v).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (tail_pos k v).le) (norm_nonneg _)
  intro x y hx hy v
  rw [← Real.norm_eq_abs]
  exact ((h.difference hx).increment hy v).trans_eq (by ring)

theorem Second.mirror (h : Second k f L) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hs : ‖x+y‖ ≤ 1) (v : Velocity) :
    |inc x f v + inc y f v| ≤ L * tail k v * (‖x+y‖ + ‖x‖*‖y‖) := by
  have he : inc x f v + inc y f v = inc (x+y) f v - inc y (inc x f) v := by
    simp only [inc,show v+y+x = v+(x+y) by abel]
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (h.first hs v) (h.second hx hy v)).trans_eq
    (by ring))

end Decay

end FengWangKac.Boltzmann
