import FengWangKac.BoltzmannPacketSumBound

/-! # Suppression of mass transverse to the axis -/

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

theorem sequence_tail (hB : 0 ≤ B) (hε : 0 < ε) (hd : 0 ≤ D) :
    (sequenceLaw B ε).real (separated D) ≤ totalAllowance ε * exp (-B*D^2) := by
  refine sum_bound hε (exp_pos _).le (fun j => ring_finite hB hε (scale_pos j)) ?_
  intro j
  refine (ring_tail hB hε (scale_pos j) hd (separated_meas D) ?_).trans
    (mul_le_mul_of_nonneg_right (allowance_le hε j) (exp_pos _).le)
  exact fun _ hv s _ => hv s

theorem Assembly.sequence_finite [IsFiniteMeasure μ] (h : Assembly μ ν B ε C) :
    IsFiniteMeasure (sequenceLaw B ε) :=
  ⟨(h.sequence_le univ).trans_lt (measure_lt_top _ _)⟩

theorem Assembly.transverse_bound [IsFiniteMeasure μ] (h : Assembly μ ν B ε C) (hd : 0 ≤ D) :
    μ.real (separated D) ≤ (C+totalAllowance ε)*exp (-(B/4)*D^2) := by
  haveI := h.finite
  haveI := h.sequence_finite
  have hb := zero_le_one.trans h.width
  rw [h.law,measureReal_add_apply,add_mul]
  refine add_le_add (h.tail D hd _ (separated_meas D) ?_) ((sequence_tail hb h.coefficient hd).trans
    (mul_le_mul_of_nonneg_left ?_ (totalAllowance_nonneg h.coefficient)))
  · intro v hv
    simpa only [axis,zero_smul,sub_zero] using hv 0
  · rw [exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem Assembly.transverse [IsFiniteMeasure μ] (h : Assembly μ ν B ε C)
    (hB : 10^14 ≤ B) :
    ∀ᶠ j in atTop, μ.real (separated (scale j/2)) ≤ tiny (scale j) := by
  have hc := add_nonneg h.constant (totalAllowance_nonneg h.coefficient)
  filter_upwards [scale_top.eventually
    (polynomial_absorb 0 (C+totalAllowance ε) one_pos one_pos)] with j hj
  rw [pow_zero,mul_one] at hj
  refine (h.transverse_bound (half_pos (scale_pos j)).le).trans ?_
  refine le_trans (b := (C+totalAllowance ε)*exp (-1*scale j^2)*tiny (scale j)) ?_
    ((mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans_eq (one_mul _))
  rw [mul_assoc,tiny,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg (scale j)),sq_nonneg (scale j)]

end Packets

end FengWangKac.Boltzmann
