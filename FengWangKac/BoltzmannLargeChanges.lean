import FengWangKac.BoltzmannSmallChanges

/-! # A uniform frequency bound for all deflections above a fixed size -/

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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

def largePart (W : Rate) (τ : ℝ) := (smallDeflection τ).compl.keep W

def LargeChanges (W : Rate) (τ : ℝ) : Prop := ∀ z, W z ≠ 0 → τ < deflection z

theorem largePart_support (W : Rate) (τ : ℝ) : LargeChanges (largePart W τ) τ :=
  fun _ h => not_le.mp ((smallDeflection τ).compl.support h)

theorem largePart_le (W : Rate) (τ : ℝ) (z : Event) : largePart W τ z ≤ W z :=
  (smallDeflection τ).compl.le W z

theorem LargeChanges.mono (h : LargeChanges W τ) (hw : ∀ z, W' z ≤ W z) :
    LargeChanges W' τ := fun z hz => h z
      (((W'.nonneg z).lt_of_ne hz.symm).trans_le (hw z)).ne'

def largeFactor (γ τ : ℝ) := (τ/π)^(γ+2)/τ^2

def largeFrequency (b : Angular) (γ τ : ℝ) := largeFactor γ τ * angleMoment b 2

theorem largeFactor_pos (γ : ℝ) (ht : 0 < τ) : 0 < largeFactor γ τ := by
  unfold largeFactor
  positivity

theorem largeFrequency_nonneg (b : Angular) (γ : ℝ) (ht : 0 < τ) :
    0 ≤ largeFrequency b γ τ :=
  mul_nonneg (largeFactor_pos _ ht).le (angleMoment_nonneg _ _)

theorem LargeChanges.speed_le (h : LargeChanges W τ) {z : Event} (hw : W z ≠ 0) :
    τ/π < speed z.1 :=
  (div_lt_iff₀ pi_pos).mpr ((h z hw).trans_le (mul_le_mul_of_nonneg_left
    (arccos_le_pi _) (speed_nonneg _)))

theorem LargeChanges.bound (h : LargeChanges W τ) (ht : 0 < τ)
    (hγ : γ ≤ -2) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) (σ : Direction) :
    W (p,σ) ≤ largeFactor γ τ * powerWeight b 2 (dot (incoming p) σ) := by
  by_cases hz : W (p,σ) = 0
  · rw [hz]
    exact mul_nonneg (largeFactor_pos _ ht).le (powerWeight_nonneg _ _ _)
  have hr : τ/π < speed p := h.speed_le (z := (p,σ)) hz
  have hp : 0 < speed p := (div_pos ht pi_pos).trans hr
  have hh : τ < speed p * arccos (dot (incoming p) σ) := h (p,σ) hz
  have hi := Real.rpow_le_rpow_of_exponent_nonpos (div_pos ht pi_pos) hr.le
    (show γ+2 ≤ 0 by linarith only [hγ])
  have he := pow_le_pow_left₀ ht.le hh.le 2
  have hy := b.nonneg (dot (incoming p) σ)
  refine ((hw (p,σ)).trans (full_dom b γ p σ)).trans ?_
  rw [largeFactor,powerWeight,Real.rpow_two,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ speed p ^ γ * b (dot (incoming p) σ) *
        (speed p * arccos (dot (incoming p) σ)) ^ 2 :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = speed p ^ (γ+2) * (b (dot (incoming p) σ) * arccos (dot (incoming p) σ)^2) := by
      rw [Real.rpow_add hp,Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)

theorem LargeChanges.bounded (h : LargeChanges W τ) (ht : 0 < τ)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : γ ≤ -2) (hw : ∀ z, W z ≤ full b γ z) :
    W.pair.Bounded (largeFrequency b γ τ) := by
  have hu (p : Pair) := (hb.power_integrable hb.exponent.2 (incoming p)).const_mul (largeFactor γ τ)
  have hi (p : Pair) : Integrable (fun σ => W (p,σ)) surface := by
    refine (hu p).mono' (W.measurable.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards with σ
    rw [Real.norm_of_nonneg (W.nonneg _)]
    exact h.bound ht hγ hw p σ
  refine ⟨largeFrequency_nonneg _ _ ht,hi,fun p => ?_⟩
  have he := integral_mono (hi p) (hu p) (h.bound ht hγ hw p)
  rw [integral_const_mul,angleMoment_eq] at he
  exact he

end FengWangKac.Boltzmann
