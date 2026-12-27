import FengWangKac.BoltzmannPacketCubic
import FengWangKac.PolynomialRadial
import FengWangKac.Flux

/-! # Polynomial velocity weights under translations and elastic collisions -/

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
variable {F G H : Pair → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tail (k : ℕ) (v : Velocity) := (bracket v ^ k)⁻¹

theorem tail_pos (k : ℕ) (v : Velocity) : 0 < tail k v :=
  inv_pos.mpr (pow_pos (bracket_pos v) k)

theorem tail_anti (h : j ≤ k) (v : Velocity) : tail k v ≤ tail j v :=
  (inv_le_inv₀ (pow_pos (bracket_pos v) k) (pow_pos (bracket_pos v) j)).mpr
    (pow_le_pow_right₀ (bracket_ge_one v) h)

theorem tail_one (k : ℕ) (v : Velocity) : tail k v ≤ 1 := by
  simpa only [tail,pow_zero,inv_one] using tail_anti (Nat.zero_le k) v

theorem tail_continuous (k : ℕ) : Continuous (tail k) := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  exact (hc.pow k).inv₀ fun v => (pow_pos (bracket_pos v) k).ne'

theorem tail_int (hk : 4 ≤ k) : Integrable (tail k) :=
  integrable_bracket_inv_four.mono' (tail_continuous k).aestronglyMeasurable
    (ae_of_all _ fun v => (Real.norm_of_nonneg (tail_pos k v).le).trans_le (tail_anti hk v))

theorem tail_local (k : ℕ) (hx : ‖x‖ ≤ 1) (v : Velocity) :
    tail k (v+x) ≤ 2^k * tail k v := by
  have h := bracket_le_dist_add v (v+x)
  rw [show v-(v+x) = -x by abel,norm_neg] at h
  have hh : bracket v ≤ 2*bracket (v+x) := by linarith only [h,hx,bracket_ge_one (v+x)]
  rw [tail,tail,← div_eq_mul_inv,le_div_iff₀ (pow_pos (bracket_pos v) _),
    inv_mul_le_iff₀ (pow_pos (bracket_pos _) _),mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (bracket_pos v).le hh k

theorem bracket_product (he : energy q = energy p) :
    bracket p.1 * bracket p.2 ≤ (bracket q.1 * bracket q.2)^2 := by
  have h : bracket p.1 * bracket p.2 ≤ 1 + energy p := by
    rw [energy]
    nlinarith only [sq_nonneg (bracket p.1-bracket p.2),bracket_sq p.1,bracket_sq p.2,
      sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖]
  rw [mul_pow,bracket_sq,bracket_sq]
  refine h.trans ?_
  rw [← he,energy]
  nlinarith only [mul_nonneg (sq_nonneg ‖q.1‖) (sq_nonneg ‖q.2‖)]

theorem tail_trade (k : ℕ) (he : energy q = energy p) :
    tail (2*k) q.1 * tail (2*k) q.2 ≤ tail k p.1 * tail k p.2 := by
  simp only [tail,← mul_inv,← mul_pow,pow_mul]
  exact (inv_le_inv₀ (by have := bracket_pos q.1; have := bracket_pos q.2; positivity)
    (by have := bracket_pos p.1; have := bracket_pos p.2; positivity)).mpr
      (pow_le_pow_left₀ (mul_nonneg (bracket_pos _).le (bracket_pos _).le)
        (bracket_product he) k)

end Decay

end FengWangKac.Boltzmann
