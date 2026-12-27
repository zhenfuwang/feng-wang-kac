import FengWangKac.BoltzmannPacketTransverse

/-! # Localization of all packets outside the selected scale -/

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

def close (R : ℝ) := {v : Velocity | ‖v‖ ≤ R/500}

theorem close_meas (R : ℝ) : MeasurableSet (close R) :=
  measurableSet_le continuous_norm.measurable measurable_const

theorem outside_close (hR : 0 < R) (hv : v ∈ (close R)ᶜ) : R/1000 ≤ ‖v‖ := by
  have h : R/500 < ‖v‖ := not_le.mp hv
  linarith

theorem remote_decay (hB : 10^9 ≤ B) (R : ℝ) :
    exp (-B*(R/1000)^2) ≤ exp (-40*R^2) := by
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hB (sq_nonneg R),sq_nonneg R]

theorem scale_gap (h : j₀ < k₀) : 1000*scale j₀ ≤ scale k₀ := by
  rw [mul_comm,← scale_succ]
  exact scale_strict.monotone h

theorem old_ring (hB : 10^14 ≤ B) (hε : 0 < ε) (h : j₀ < k₀) :
    (ringLaw B ε (scale j₀)).real (close (scale k₀))ᶜ ≤
      allowance ε j₀ * exp (-40*scale k₀^2) := by
  have hb : 0 ≤ B := by linarith
  have hk := scale_pos k₀
  refine (ring_tail hb hε (scale_pos j₀) (by positivity : 0 ≤ scale k₀/1000)
    (close_meas _).compl ?_).trans (mul_le_mul (allowance_le hε j₀)
      (remote_decay (by linarith) _) (exp_pos _).le (allowance_nonneg hε _))
  intro v hv s hs
  have he := norm_sub_norm_le v (axis s)
  rw [axis_norm] at he
  have hv' : scale k₀/500 < ‖v‖ := not_le.mp hv
  linarith [scale_gap h]

theorem future_ring (hB : 0 ≤ B) (hε : 0 < ε) (h : k₀ < j₀) (S : Set Velocity) :
    (ringLaw B ε (scale j₀)).real S ≤ allowance ε j₀ * exp (-40*scale k₀^2) := by
  haveI := ring_finite hB hε (scale_pos j₀)
  refine (measureReal_mono (subset_univ S)).trans
    ((ring_mass hB hε (scale_pos j₀)).trans ?_)
  rw [allowance,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (ringConstant_nonneg hε)
  rw [packetMass,exp_le_exp]
  have hk := scale_pos k₀
  linarith only [pow_le_pow_left₀ (by positivity) (scale_gap h) 2,sq_nonneg (scale k₀)]

theorem other_scales (hB : 10^14 ≤ B) (hε : 0 < ε) (k : ℕ) :
    (exceptLaw B ε k).real (close (scale k))ᶜ ≤ totalAllowance ε * exp (-40*scale k^2) := by
  refine except_bound (by linarith) hε (exp_pos _).le k ?_
  intro j hj
  rcases lt_or_gt_of_ne hj with h|h
  · exact old_ring hB hε h
  · exact future_ring (by linarith) hε h _

end Packets

end FengWangKac.Boltzmann
