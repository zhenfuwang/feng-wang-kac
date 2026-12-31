import FengWangKac.BoltzmannPredictSafe
import FengWangKac.SharpFullMarginal

/-! # Summation up to an arbitrary fixed number of unrevealed labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {m : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
variable {I J B' : ℝ}
variable {ρ : Velocity → ℝ} {q₁ : Velocity → ℝ} {q₂ H : Pair → ℝ}
variable {hf : PositiveDensity f} {hg : PositiveDensity g}
variable {E : Type*} [MeasurableSpace E] {π₀ : Measure E}
variable {D₀ : Jump π₀} {y : E → ℝ} {U : E × Direction → ℝ} {P : Event → ℝ}
open ParticleFI ParticleFI.Marginal
variable {a₀ j₀ k₀ n₀ : ℕ} {i₀ i₁ : Fin m}
variable {e : Fin j₀ ⊕ Fin m ≃ Fin n}

open Finset

theorem prefix_sum {H : ℕ → ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A) (hm : 1 ≤ m)
    (hn : m ≤ n) (h₀ : H 0 = 0) (hi : 0 ≤ blockStep H 0)
    (hu : ∀ j, j+1 ≤ n → blockStep H j ≤ B)
    (hl : ∀ j, j+m ≤ n → blockStep H j ≤ ε + A*(H (j+2) - 2*H (j+1) + H j)) :
    H n ≤ n*ε + (A+m)*B := by
  let r := n-m
  have hr : r+m = n := Nat.sub_add_cancel hn
  have hs : ∑ j ∈ range r, blockStep H j ≤
      ∑ j ∈ range r, (ε + A*(blockStep H (j+1) - blockStep H j)) := by
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    refine (hl j (by omega)).trans_eq ?_
    unfold blockStep
    ring
  have he : (∑ j ∈ range r, blockStep H j) = H r - H 0 := sum_range_sub H _
  rw [he,h₀,sub_zero,sum_add_distrib,← Finset.mul_sum,sum_range_sub,Finset.sum_const,
    card_range,nsmul_eq_mul] at hs
  have hp : H r ≤ n*ε + A*B := hs.trans (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hε)
    (mul_le_mul_of_nonneg_left ((sub_le_self _ hi).trans (hu r (by omega))) hA))
  have ht : ∀ k : ℕ, k ≤ m → H (r+k) ≤ H r + k*B := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hu (r+k) (by omega)
      unfold blockStep at hh
      rw [← Nat.add_assoc]
      push_cast
      linarith only [hh,ih (by omega)]
  have hh := ht m le_rfl
  rw [hr] at hh
  linarith only [hp,hh]

theorem full_block (hn : 0 < n) (F : Configuration n → ℝ) (g : Velocity → ℝ) :
    blockD F g n = n * normalizedEntropy F (tensorDensity g) := by
  rw [blockD_eq le_rfl,marginal_self,totalEntropy_eq hn]

theorem sum_entropy (hs : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity g))
    (hg : PositiveDensity g) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hm : 2 ≤ m) (hn : m ≤ n)
    (hu : ∀ j, j+1 ≤ n → blockStep (blockD F g) j ≤ B)
    (hl : ∀ j, j+m ≤ n → blockStep (blockD F g) j ≤
      ε + A*(blockD F g (j+2) - 2*blockD F g (j+1) + blockD F g j)) :
    n * normalizedEntropy F (tensorDensity g) ≤ n*ε + (A+m)*B := by
  rw [← full_block (show 0 < n by omega)]
  exact prefix_sum hε hA (by omega) hn (blockD_zero hF hg)
    (convex_blocks hs hF hg (hm.trans hn)).initial hu hl

end Late
end FengWangKac.Boltzmann
