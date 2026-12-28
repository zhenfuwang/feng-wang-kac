import FengWangKac.BoltzmannAppendixSpatialSeries

/-! # Geometric majorants for velocity derivatives of the time expansion -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def series (seq : ℕ → Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  ∑' n, t^n * seq n v

def derived (seq : ℕ → Velocity → ℝ) (n : ℕ) (v : Velocity) :=
  ((n:ℝ)+1) * seq (n+1) v

structure Major (n : ℕ) (seq : ℕ → Velocity → ℝ) (K A L R : ℝ) : Prop where
  amplitude : 0 < K
  growth : 0 < A
  scale : 1 ≤ L
  bound : ∀ i, Guard n (seq i) (K * A^i) L R

theorem series_zero (seq : ℕ → Velocity → ℝ) : series seq 0 = seq 0 := by
  funext v
  rw [series,tsum_eq_single 0]
  · simp
  intro n hn
  rw [zero_pow hn,zero_mul]

namespace Major

theorem direction (h : Major (n+1) seq K A L R) (j : Fin 3) :
    Major n (fun i => D (basis j) (seq i)) (K*L) A L R := by
  refine ⟨mul_pos h.amplitude (zero_lt_one.trans_le h.scale),h.growth,h.scale,fun i => ?_⟩
  rw [mul_right_comm K]
  exact (h.bound i).direction j

theorem term (h : Major n seq K A L R) (ht : |t| * A ≤ d) (i : ℕ) :
    Guard n (fun v => t^i * seq i v) (K * d^i) L R := by
  have hk := h.amplitude
  have ha := h.growth
  refine ((h.bound i).scale (t^i)).mono (zero_le_one.trans h.scale) ?_
  rw [abs_pow,mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht i) hk.le

theorem summable (h : Major n seq K A L R) (ht : |t| * A < 1) (v : Velocity) :
    Summable fun i => t^i * seq i v :=
  cap_summable ((summable_geometric_of_lt_one
    (mul_nonneg (abs_nonneg _) h.growth.le) ht).mul_left K)
    (fun i => (h.term (t := t) le_rfl i).cap) v

theorem guard (h : Major n seq K A L R) (ht : |t| * A ≤ 1/2) :
    Guard n (series seq t) (2*K) L R := by
  have hs := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num : (1:ℝ)/2 < 1)
  have hh := guard_tsum (hs.mul_left K) (h.term ht)
  rw [hs.tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    show K*(1-1/2)⁻¹ = 2*K by ring] at hh
  exact hh

theorem direction_series (h : Major (n+1) seq K A L R) (ht : |t| * A < 1) (j : Fin 3) :
    D (basis j) (series seq t) = series (fun i => D (basis j) (seq i)) t := by
  have hs := summable_geometric_of_lt_one (mul_nonneg (abs_nonneg _) h.growth.le) ht
  refine (direction_tsum (hs.mul_left K) (h.term (t := t) le_rfl) (basis j)).trans ?_
  funext v
  exact tsum_congr fun i => congrFun (direction_scale (h.bound i).diff (t^i) (basis j)) v

end Major

end Regularized
end Appendix

end FengWangKac.Boltzmann
