import FengWangKac.BoltzmannPacketRingTail

/-! # Summing packet estimates while omitting one selected scale -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

def totalAllowance (ε : ℝ) := ∑' j, allowance ε j

theorem totalAllowance_nonneg (hε : 0 < ε) : 0 ≤ totalAllowance ε :=
  tsum_nonneg (allowance_nonneg hε)

theorem sum_bound (hε : 0 < ε) (hA : 0 ≤ A) {m : ℕ → Measure Velocity}
    (hf : ∀ j, IsFiniteMeasure (m j)) (hs : ∀ j, (m j).real H₁ ≤ allowance ε j * A) :
    (Measure.sum m).real H₁ ≤ totalAllowance ε * A := by
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (totalAllowance_nonneg hε) hA) ?_
  rw [Measure.sum_apply_of_countable,totalAllowance,← tsum_mul_right,
    ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (allowance_nonneg hε j) hA)
      ((allowance_sum ε).mul_right A)]
  apply ENNReal.tsum_le_tsum
  intro j
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    ENNReal.ofReal_le_ofReal (hs j)

def exceptLaw (B ε : ℝ) (k : ℕ) :=
  Measure.sum (fun j => if j = k then 0 else ringLaw B ε (scale j))

theorem except_eq (B ε : ℝ) (k : ℕ) :
    sequenceLaw B ε = ringLaw B ε (scale k) + exceptLaw B ε k := by
  ext S hS
  rw [sequenceLaw,Measure.sum_apply _ hS,ENNReal.tsum_eq_add_tsum_ite k,Measure.add_apply,
    exceptLaw,Measure.sum_apply _ hS]
  congr 1
  apply tsum_congr
  intro j
  split <;> rfl

theorem except_bound (hB : 0 ≤ B) (hε : 0 < ε) (hA : 0 ≤ A) (k : ℕ)
    (hs : ∀ j, j ≠ k → (ringLaw B ε (scale j)).real H₁ ≤ allowance ε j * A) :
    (exceptLaw B ε k).real H₁ ≤ totalAllowance ε * A := by
  apply sum_bound hε hA
  · intro j
    split
    · infer_instance
    · exact ring_finite hB hε (scale_pos j)
  · intro j
    split
    · exact mul_nonneg (allowance_nonneg hε j) hA
    · exact hs j ‹_›

theorem Assembly.without (h : Assembly μ ν B ε C) (k : ℕ) :
    μ = (ν + exceptLaw B ε k) + ringLaw B ε (scale k) := by
  rw [h.law,except_eq _ _ k,add_comm (ringLaw B ε (scale k)),add_assoc]

theorem Assembly.except_finite [IsFiniteMeasure μ] (h : Assembly μ ν B ε C) (k : ℕ) :
    IsFiniteMeasure (exceptLaw B ε k) := by
  have he := h.sequence_le
  rw [except_eq _ _ k] at he
  exact ⟨lt_of_le_of_lt ((le_add_of_nonneg_left (Measure.zero_le _)).trans he univ)
    (measure_lt_top _ _)⟩

end Packets

end FengWangKac.Boltzmann
