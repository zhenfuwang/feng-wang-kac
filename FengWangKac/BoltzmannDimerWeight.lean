import FengWangKac.BoltzmannDimerPrimitive

/-! # Cost of keeping the coefficient at the original population size -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal

namespace Dimer
variable {D : Dimer N}

theorem log_factorial_upper (hN : 0 < N) :
    log (N.factorial : ℝ) ≤ N * log N - N + 1 + log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have he := log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [log_div hp.ne' (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at he
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
    linarith only [he,ih]

theorem weight_lower (hN : 0 < N) :
    N - 1 - log N ≤ log (weight N 1 N) := by
  rw [weight,mul_one,log_div (by positivity) (by positivity),log_pow]
  linarith only [log_factorial_upper hN]

theorem coefficient_bound (hN : 0 < N) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) :
    a N ≤ exp (log (egf N 1 N a) - N + 1 + log N) := by
  have hp : 0 < weight N 1 N := by unfold weight; positivity
  have he : weight N 1 N * a N ≤ egf N 1 N a :=
    single_le_sum (f := fun j => weight N 1 j * a j)
      (fun j _ => mul_nonneg (weight_nonneg N zero_le_one j) (ha j))
      (Finset.mem_range.mpr (Nat.lt_succ_self N))
  rcases (ha N).eq_or_lt with h|h
  · exact h.symm.trans_le (exp_pos _).le
  have ht := log_le_log (mul_pos hp h) he
  rw [log_mul hp.ne' h.ne'] at ht
  exact (log_le_iff_le_exp h).mp (by linarith only [ht,weight_lower hN])

end Dimer

end Matching

end FengWangKac.Boltzmann
