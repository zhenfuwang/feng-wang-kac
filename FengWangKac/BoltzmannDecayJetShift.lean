import FengWangKac.BoltzmannDecayJet

/-! # A finite velocity difference consumes one weighted derivative -/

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

variable {P : Velocity → E}

theorem Jet.shifted (h : Jet k m P L) (hx : ‖x‖ ≤ 1) :
    Jet k m (translate x P) (L*2^k) := by
  induction m generalizing E with
  | zero =>
    rw [Jet]
    exact ⟨h.continuous.comp (continuous_id.add (continuous_const (y := x))),h.local_bound hx⟩
  | succ m ih =>
    rw [Jet,translate_derivative]
    exact ⟨translate_smooth x h.smooth,h.local_bound hx,ih h.derivative⟩

theorem Jet.difference (h : Jet k (m+1) P L) (hx : ‖x‖ ≤ 1) :
    Jet k m (inc x P) (L*2^k*‖x‖) := by
  induction m generalizing E with
  | zero =>
    rw [Jet]
    exact ⟨(inc_smooth x h.smooth).continuous,h.increment hx⟩
  | succ m ih =>
    rw [Jet,inc_derivative x h.smooth]
    exact ⟨inc_smooth x h.smooth,h.increment hx,ih h.derivative⟩

theorem Jet.lower (h : Jet k (m+1) P L) : Jet k m P L := by
  induction m generalizing E with
  | zero =>
    rw [Jet]
    exact ⟨h.continuous,h.value⟩
  | succ m ih =>
    rw [Jet]
    exact ⟨h.smooth,h.value,ih h.derivative⟩

theorem Jet.mono (h : Jet k m P L) (hle : L ≤ M) : Jet k m P M := by
  have hv (v) := (h.value v).trans
    (mul_le_mul_of_nonneg_right hle (tail_pos _ v).le)
  induction m generalizing E with
  | zero =>
    rw [Jet]
    exact ⟨h.continuous,hv⟩
  | succ m ih =>
    rw [Jet]
    exact ⟨h.smooth,hv,ih h.derivative (fun v => (h.derivative.value v).trans
      (mul_le_mul_of_nonneg_right hle (tail_pos _ v).le))⟩

end Decay

end FengWangKac.Boltzmann
