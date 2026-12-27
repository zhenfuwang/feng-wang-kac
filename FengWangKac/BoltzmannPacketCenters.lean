import FengWangKac.BoltzmannPacketLocation

/-! # The uniform law of axial centers and its small-interval estimate -/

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

def centers (R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (20/R) • (volume : Measure ℝ).restrict (segment R)

instance centers_finite (R : ℝ) : IsFiniteMeasure (centers R) := by
  constructor
  rw [centers,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,segment,Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem centers_probability (hr : 0 < R) : IsProbabilityMeasure (centers R) := by
  constructor
  rw [centers,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,segment,
    Real.volume_Icc,← ENNReal.ofReal_mul (by positivity),
    show 20/R*(R - 19*R/20) = 1 by field_simp; ring,ENNReal.ofReal_one]

theorem centers_ae (R : ℝ) : ∀ᵐ s ∂centers R, s ∈ segment R :=
  Measure.ae_smul_measure (ae_restrict_mem (show MeasurableSet (segment R) from measurableSet_Icc)) _

theorem reach_probability (hr : 0 < R) (ha : 0 ≤ A) (z ξ η : Velocity) :
    (centers R).real (reachInterval R A z ξ η) ≤
      400/R * (A/R + (‖ξ‖+‖η‖)) := by
  have hu : centers R (reachInterval R A z ξ η) ≤
      ENNReal.ofReal (20/R) * volume (reachInterval R A z ξ η) :=
    mul_le_mul_left' (Measure.restrict_le_self _) _
  have hf : volume (reachInterval R A z ξ η) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  refine h.trans ?_
  change 20/R * volume.real (reachInterval R A z ξ η) ≤ _
  rw [interval_length hr ha]
  exact le_of_eq (by ring)

theorem reach_average (hr : 0 < R) (ha : 0 ≤ A) (hB : 0 ≤ B)
    {G : ℝ → ℝ} (hi : Integrable G (centers R)) (z ξ η : Velocity)
    (hu : ∀ s ∈ segment R, G s ≤ B)
    (hl : ∀ s ∈ segment R, 0 < G s → s ∈ reachInterval R A z ξ η) :
    (∫ s, G s ∂centers R) ≤ B * (400/R * (A/R + (‖ξ‖+‖η‖))) := by
  have hm : MeasurableSet (reachInterval R A z ξ η) := measurableSet_closedBall
  have h : (∫ s, G s ∂centers R) ≤ ∫ s, (reachInterval R A z ξ η).indicator (fun _ => B) s
      ∂centers R := by
    apply integral_mono_ae hi ((integrable_const _).indicator hm)
    filter_upwards [centers_ae R] with s hs
    by_cases he : s ∈ reachInterval R A z ξ η
    · rw [Set.indicator_of_mem he]
      exact hu s hs
    rw [Set.indicator_of_notMem he]
    exact le_of_not_gt (mt (hl s hs) he)
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (reach_probability hr ha z ξ η) hB)

end Packets

end FengWangKac.Boltzmann
