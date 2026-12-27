import FengWangKac.BoltzmannMatchingIsolation
import FengWangKac.BoltzmannShortEntropy
import FengWangKac.BoltzmannOuterPower
import FengWangKac.BoltzmannSpeedProduction

/-! # The squared small-change increment is charged only to marked velocities -/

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

namespace Matching

theorem radial_min (hγ : VerySoft γ) (hr : 0 ≤ r) :
    (min r 1)^2 * radialFactor γ r ≤ 1 := by
  rcases le_total r 1 with hs|hs
  · rw [min_eq_left hs,mul_comm,sq,← mul_assoc]
    exact (mul_le_of_le_one_right
      (mul_nonneg (radialFactor_nonneg _ hr) hr) hs).trans (radialFactor_times_speed hγ.1.le hr hs)
  rw [min_eq_right hs,one_pow,one_mul]
  exact radialFactor_above hγ hs

def stepCap (C : ℝ) (b : Angular) := (8*capMass*C)^2*b.betaTwo

theorem stepCap_nonneg (C : ℝ) (b : Angular) : 0 ≤ stepCap C b :=
  mul_nonneg (sq_nonneg _) b.second_pos.le

theorem step_bound (hc : TestBound kernelPair C) (hR : 1 ≤ R)
    (hm : MeasurableSet A₁) (hE : Symmetric A₁) (h : i ≠ j)
    (hγ : VerySoft γ) (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (V : Configuration n) :
    carreStep W i j (observable R A₁) V ≤ stepCap C b*R^4 := by
  let r := speed (extract i j V)
  refine (angular_shift_square hb hw (jump hc hR hm hE h V)).trans ?_
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radial_min hγ (speed_nonneg (extract i j V)))
      (sq_nonneg (8*capMass*C*R^2))) b.second_pos.le
  unfold stepCap
  linarith only [hu]

theorem Remote.step_zero (hr : Remote H₁ A₁) (hm : MeasurableSet A₁)
    (hE : Symmetric A₁) (hR : 1 ≤ R) (h : i ≠ j) (hs : SmallChanges W)
    (hi : V i ∉ H₁) (hj : V j ∉ H₁) :
    carreStep W i j (observable R A₁) V = 0 := by
  unfold carreStep
  have hu (σ) : W (extract i j V,σ) * jumpDiff i j (observable R A₁) V σ ^ 2 = 0 := by
    by_cases hw : W (extract i j V,σ) = 0
    · rw [hw,zero_mul]
    rw [hr.no_jump hm hE hR h hi hj ((shift_le_deflection _ _).trans (hs _ hw))]
    ring
  unfold jumpDiff at hu
  simp only [hu,integral_zero]

theorem Remote.carre (hr : Remote H₁ A₁) (hm : MeasurableSet A₁)
    (hE : Symmetric A₁) (hc : TestBound kernelPair C) (hR : 1 ≤ R) (hn : 2 ≤ n)
    (hγ : VerySoft γ) (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (hs : SmallChanges W) (V : Configuration n) :
    carreMean W (observable R A₁) V ≤ stepCap C b*R^4 * sampleMean (mark H₁) V := by
  rw [carreMean,← normalized_projection hn (mark H₁) V,mul_left_comm,pairs_mul _ (stepCap C b*R^4)]
  refine mul_le_mul_of_nonneg_left (pairs_mono (fun i j hij => ?_)) (normalization_pos hn).le
  have hp := mul_nonneg (stepCap_nonneg C b) (show 0 ≤ R^4 by positivity)
  by_cases hj : V i ∈ H₁ ∨ V j ∈ H₁
  · refine (step_bound hc hR hm hE hij.ne hγ hb hw V).trans (le_mul_of_one_le_right hp ?_)
    rcases hj with hi|hj
    · rw [show mark H₁ (V i) = 1 from indicator_of_mem hi _]
      exact le_add_of_nonneg_right (mark_nonneg _ _)
    rw [show mark H₁ (V j) = 1 from indicator_of_mem hj _]
    exact le_add_of_nonneg_left (mark_nonneg _ _)
  rw [hr.step_zero hm hE hR hij.ne hs (not_or.mp hj).1 (not_or.mp hj).2]
  exact mul_nonneg hp (add_nonneg (mark_nonneg _ _) (mark_nonneg _ _))

end Matching

end FengWangKac.Boltzmann
