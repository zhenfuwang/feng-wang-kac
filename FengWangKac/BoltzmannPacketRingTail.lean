import FengWangKac.BoltzmannPacketInputMass

/-! # The two translated tails of a pair of packets -/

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

def distant (D : ℝ) := {v : Velocity | D ≤ ‖v‖}

theorem distant_meas (D : ℝ) : MeasurableSet (distant D) :=
  measurableSet_le measurable_const continuous_norm.measurable

def ringConstant (ε : ℝ) := 2*(ε*radialMass 0)

theorem ringConstant_nonneg (hε : 0 < ε) : 0 ≤ ringConstant ε :=
  mul_nonneg zero_le_two (mul_nonneg hε.le (radialMass_nonneg _))

theorem ring_tail (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) (hd : 0 ≤ D)
    (hm : MeasurableSet H₁)
    (hs : ∀ v ∈ H₁, ∀ s : ℝ, |s| ≤ R → D ≤ ‖v-axis s‖) :
    (ringLaw B ε R).real H₁ ≤ ringConstant ε*packetMass R*exp (-B*D^2) := by
  haveI := offset_finite hB hε hR
  have hl : ∀ s ∈ segment R, ∀ v, longPoint s v ∈ H₁ → v ∈ distant D := by
    intro s hs' v hv
    obtain ⟨ha,hb⟩ := hs'
    have he := hs _ hv s (by rw [abs_of_nonneg (by linarith : 0 ≤ s)]; exact hb)
    simpa only [distant,mem_setOf_eq,longPoint,add_sub_cancel_left] using he
  have hu : ∀ v, shortPoint R v ∈ H₁ → v ∈ distant D := by
    intro v hv
    have he := hs _ hv (-R) (by rw [abs_neg,abs_of_pos hR])
    simpa only [distant,mem_setOf_eq,shortPoint,add_sub_cancel_left] using he
  refine (current_upper hR hm hl hu).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (offset_tail hB hε hR hd (distant_meas D) (fun _ hv => hv)) zero_le_two).trans_eq ?_
  unfold ringConstant
  ring

theorem ring_mass (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    (ringLaw B ε R).real univ ≤ ringConstant ε*packetMass R := by
  simpa using ring_tail hB hε hR (le_rfl : (0:ℝ) ≤ 0) MeasurableSet.univ
    (fun _ _ _ _ => norm_nonneg _)

def allowance (ε : ℝ) (j : ℕ) := ringConstant ε * exp (-(1/2)*scale j^2)

theorem allowance_nonneg (hε : 0 < ε) (j : ℕ) : 0 ≤ allowance ε j :=
  mul_nonneg (ringConstant_nonneg hε) (exp_pos _).le

theorem allowance_sum (ε : ℝ) : Summable (allowance ε) :=
  (decay_sum (by norm_num : (0:ℝ) < 1/2)).mul_left (ringConstant ε)

theorem allowance_le (hε : 0 < ε) (j : ℕ) :
    ringConstant ε*packetMass (scale j) ≤ allowance ε j := by
  apply mul_le_mul_of_nonneg_left _ (ringConstant_nonneg hε)
  rw [packetMass,Real.exp_le_exp]
  nlinarith [sq_nonneg (scale j)]

end Packets

end FengWangKac.Boltzmann
