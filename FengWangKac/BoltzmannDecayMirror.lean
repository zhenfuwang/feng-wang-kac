import FengWangKac.BoltzmannDecaySecond
import FengWangKac.BoltzmannProductTaylor

/-! # Cancellation in products of functions with two controlled differences -/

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

theorem abs_product {a b : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_sum {a b : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a+b| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem Second.pair_small (hf : Second k f L) (hg : Second k g M)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hs : ‖x+y‖ ≤ 1) (he : ‖y‖ = ‖x‖) (p : Pair) :
    |pairIncrement f g p x + pairIncrement f g p y| ≤
      L*M * (tail k p.1 * tail k p.2) * (2*‖x+y‖ + 4*‖x‖^2) := by
  have hn : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  have hm : ‖-y‖ ≤ 1 := by rwa [norm_neg]
  have hu : ‖-x + -y‖ ≤ 1 := by rwa [← neg_add,norm_neg]
  have hh := abs_sum (abs_sum
    (abs_product (hf.mirror hx hy hs p.1) (hg.value p.2))
    (abs_product (hf.value p.1) (hg.mirror hn hm hu p.2)))
    (abs_sum (abs_product (hf.first hx p.1) (hg.first hn p.2))
      (abs_product (hf.first hy p.1) (hg.first hm p.2)))
  simp only [← neg_add,norm_neg,he] at hh
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  congr 1
  simp only [pairIncrement,inc,sub_eq_add_neg]
  ring

theorem Second.product_bound (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (he : energy q = energy p) :
    |product f g q| ≤ L*M * (tail k p.1 * tail k p.2) := by
  refine (abs_product (hf.value q.1) (hg.value q.2)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (tail_trade k he) (mul_nonneg hf.nonneg hg.nonneg)

theorem Second.pair_large (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (p : Pair) (σ : Direction) :
    |mirrorSum (product f g) p σ| ≤ L*M * (tail k p.1 * tail k p.2) * 4 := by
  have h := hf.product_bound hg (p := p) (q := p) rfl
  have hi (d : Direction) :=
    (abs_sub _ _).trans (add_le_add (hf.product_bound hg (energy_outgoing p d)) h)
  exact (abs_sum (hi σ) (hi (Boltzmann.mirror (incoming p) σ))).trans_eq (by ring)

end Decay

end FengWangKac.Boltzmann
