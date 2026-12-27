import FengWangKac.BoltzmannPacketBulk

/-! # Cross terms with exceptional inputs and the full one-step bounds -/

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

/-- An exact decomposition at a single scale. The offset law includes the weight of one packet. -/
structure Split (μ : Measure Velocity) (R M : ℝ) where
  offsets : Measure Velocity
  central : Measure Velocity
  exceptional : Measure Velocity
  centralFinite : IsFiniteMeasure central
  exceptionalFinite : IsFiniteMeasure exceptional
  centralNear : ∀ᵐ v ∂central, Near R 0 v
  control : Offsets offsets R M
  small : exceptional.real univ ≤ M * exp (-40*R^2)
  law : μ = (central + current offsets R) + exceptional

structure RowBound (G : Pair → ℝ) (μ : Measure Velocity) (B : ℝ) : Prop where
  integrable : Integrable G (μ.prod μ)
  mean : ∀ v, (∫ w, G (v,w) ∂μ) ≤ B

theorem Split.estimate (hS : Split μ R M) (hr : 0 < R) (hG : Response G₁ R γ b H₁)
    (hB : 0 ≤ B) (hi : RowBound G₁ μ B) :
    Integrable G₁ ((longLaw R hS.offsets).prod (shortLaw R hS.offsets)) ∧
    meanPair G₁ μ μ ≤ 2*meanPair G₁ (longLaw R hS.offsets) (shortLaw R hS.offsets) +
      2*(M * exp (-40*R^2))*B := by
  haveI := hS.control.finite
  haveI := hS.centralFinite
  haveI := hS.exceptionalFinite
  obtain ⟨hi,he⟩ := hi
  rw [hS.law] at hi he
  rw [congrArg (fun ν => meanPair G₁ ν ν) hS.law]
  have h₁ := (split_integrable hi).1.1
  have h₂ := (split_integrable h₁).2.2
  rw [current] at h₂
  refine ⟨(split_integrable h₂).1.2,?_⟩
  refine (drop_bad hG.symmetric hG.nonneg hi (ae_of_all _ he)).trans ?_
  rw [hG.bulk hr hS.centralNear hS.control h₁]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hS.small two_pos.le) hB)

theorem Split.total (hS : Split μ R M) (hr : 0 < R) (hG : Response G₁ R γ b H₁)
    (hB : 0 ≤ B) (hi : RowBound G₁ μ B) (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : γ ≤ 0) :
    meanPair G₁ μ μ ≤ 2*(stripCost ν₀ D M * intensity γ R) + 2*(M * exp (-40*R^2))*B := by
  obtain ⟨ha,hu⟩ := hS.estimate hr hG hB hi
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hG.opposite_total hb hγ hr hS.control ha) two_pos.le) le_rfl)

theorem Split.ball (hS : Split μ R M) (hr : 0 < R) (hG : Response G₁ R γ b H₁)
    (hB : 0 ≤ B) (hi : RowBound G₁ μ B) (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : γ ≤ 0)
    (hz : z ∈ zone R) (ha : 0 ≤ A) (hs : H₁ ⊆ Metric.closedBall z (A/R)) :
    meanPair G₁ μ μ ≤ 2*(ballCost ν₀ D M A * intensity γ R / R^6) + 2*(M * exp (-40*R^2))*B := by
  obtain ⟨hx,hu⟩ := hS.estimate hr hG hB hi
  exact hu.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hG.opposite_ball hb hγ hr hS.control hx hz ha hs) two_pos.le) le_rfl)

end Packets

end FengWangKac.Boltzmann
