import FengWangKac.LandauCutContact

/-! # Polynomial decay propagated uniformly through both regularizations -/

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

theorem Solution.decay (hu : Solution ε R B T f u τ) (hn : 2 ≤ n)
    (hc : WeightedTrace n C) (hC : 0 < C) (hK : 0 ≤ K) (hf : ∀ x, f x ≤ K*weight n x)
    (ht : t ∈ Icc 0 τ) (x : Velocity) : u t x ≤ exp (exponent B C*t)*K*weight n x := by
  refine barrier (R := 2*R) hu.continuous (weight_pos n) (weight_smooth n).continuous
    (exponent_pos hu.start.level hC).le hK ?_ ?_ ?_ ht x
  · intro r hr y hy
    rw [(hu.data r hr).support y hy]
    exact mul_nonneg hK (weight_pos _ _).le
  · rwa [hu.initial]
  intro r hr y M hm hh hy
  have hi := Ioc_subset_Icc_self hr
  exact ⟨_,hu.equation r hi y,touch hu.core (hu.data r hi) hn hc hC (hK.trans_lt hm) hh hy⟩

theorem uniform_decay (hB : 0 < B) (T : ℝ) (hn : 2 ≤ n) (hK : 0 < K) :
    ∃ L : ℝ, 0 < L ∧ ∀ ⦃ε R f u τ⦄, Solution ε R B T f u τ →
      (∀ x, f x ≤ K*weight n x) → ∀ t ∈ Icc 0 τ, ∀ x, u t x ≤ L*weight n x := by
  obtain ⟨C,hC,hc⟩ := laplace_weight n
  refine ⟨exp (exponent B C*T)*K,by positivity,?_⟩
  intro ε R f u τ hu hf t ht x
  refine (hu.decay hn hc hC hK.le hf ht x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hu.time.2)
      (exponent_pos hB hC).le)) hK.le) (weight_pos _ _).le

theorem uniform_trace (hB : 0 < B) (T : ℝ) (hK : 0 < K) :
    ∃ L : ℝ, 0 < L ∧ ∀ ⦃ε R f u τ⦄, Solution ε R B T f u τ →
      (∀ x, f x ≤ K*weight 2 x) → ∀ t ∈ Icc 0 τ, ∀ x S,
      Frame ε (u t) x S → frameTrace S ≤ L := by
  obtain ⟨A,hA,ha⟩ := uniform_decay hB T (le_rfl : 2 ≤ 2) hK
  have := cost_nonneg
  refine ⟨3*A*cost+1,by positivity,?_⟩
  intro ε R f u τ hu hf t ht x S hS
  refine (hS.trace hu.core (hu.smooth ht).continuous (K := A) ?_).trans (le_add_of_nonneg_right zero_le_one)
  intro y
  rw [abs_of_nonneg (hu.nonneg ht y)]
  exact ha hu hf t ht y

end Cut

end Landau

end FengWangKac
