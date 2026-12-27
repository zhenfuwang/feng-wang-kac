import FengWangKac.BoltzmannEventCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Separating small deflections and the singular region near the diagonal -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

def deflection (z : Event) := speed z.1 * arccos (cosine z.1 z.2)

theorem deflection_measurable : Measurable deflection :=
  (continuous_speed.measurable.comp measurable_fst).mul (measurable_arccos.comp measurable_cosine)

theorem deflection_nonneg (z : Event) : 0 ≤ deflection z :=
  mul_nonneg (speed_nonneg _) (arccos_nonneg _)

theorem deflection_exchange (z : Event) : deflection (exchange z) = deflection z := by
  change speed z.1.swap * arccos (cosine z.1.swap (-z.2)) = _
  rw [speed_swap]
  by_cases h : speed z.1 = 0
  · simp [deflection,h]
  rw [cosine_swap h]
  rfl

theorem shift_le_deflection (p : Pair) (σ : Direction) :
    ‖shift p σ‖ ≤ deflection (p,σ) := by
  let s := arccos (dot (incoming p) σ)
  have hs : cos s = dot (incoming p) σ :=
    cos_arccos (abs_le.mp (abs_dot _ _)).1 (abs_le.mp (abs_dot _ _)).2
  have hc := cos_two_mul (s/2)
  rw [mul_div_cancel₀ _ two_ne_zero,hs] at hc
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs : |sin (s/2)| ≤ |s/2|) 2
  rw [sq_abs,sq_abs] at hh
  have hd : 1-dot (incoming p) σ ≤ 2*s^2 := by linarith [sq_nonneg s,Real.sin_sq_add_cos_sq (s/2)]
  apply le_of_sq_le_sq _ (deflection_nonneg _)
  rw [shift_square]
  change _ ≤ (speed p * s)^2
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ speed p^2/2)).trans_eq (by ring)

def smallDeflection (s : ℝ) : EventCut where
  region := {z | deflection z ≤ s}
  measurable := measurableSet_le deflection_measurable measurable_const
  reverse z := by
    change deflection (Boltzmann.reverse z) ≤ s ↔ _
    rw [deflection,reverse_speed,reverse_cosine]
    rfl
  exchange z := by simp only [mem_setOf_eq,deflection_exchange]
  mirror p σ := by
    have he : cosine p (Boltzmann.mirror (incoming p) σ) = cosine p σ := dot_mirror _ _
    simp only [mem_setOf_eq,deflection,he]

def DiagonalZone (γ : ℝ) (p : Pair) : Prop :=
  speed p ≤ 1 ∧ pairSize p^2 * speed p^(γ+3) ≤ 1

theorem continuous_pairSize : Continuous pairSize := continuous_const.add continuous_energy

def diagonalCut (γ : ℝ) : EventCut where
  region := {z | DiagonalZone γ z.1}
  measurable := by
    have hm : Measurable (fun z : Event => speed z.1) :=
      continuous_speed.measurable.comp measurable_fst
    exact (measurableSet_le hm measurable_const).inter
      (measurableSet_le (((continuous_pairSize.measurable.comp measurable_fst).pow_const (2 : ℕ)).mul
        (hm.pow_const (γ+3))) measurable_const)
  reverse z := by
    change DiagonalZone γ (before (reversal z)) ↔ DiagonalZone γ z.1
    rw [before_reverse,after]
    simp only [DiagonalZone,speed_outgoing,pairSize_outgoing]
  exchange z := by
    change DiagonalZone γ z.1.swap ↔ DiagonalZone γ z.1
    simp only [DiagonalZone,speed_swap,pairSize_swap]
  mirror _ _ := Iff.rfl

end FengWangKac.Boltzmann
