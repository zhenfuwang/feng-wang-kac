import FengWangKac.BoltzmannPacketGain

/-! # Optimizing the competition between created edges and accidental matches -/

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

theorem crowd (P : Pattern R) (hr : 0 < R) (hD : 0 < D)
    (hp : (μ.prod μ).real P.enlarged ≤ D * r^2 / R^6) (n : ℕ) :
    P.crowdCost μ n ≤ D * exp 1 * ((n:ℝ)*r)^2 / R^6 := by
  have he := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)
  have : 0 ≤ (n:ℝ) := by positivity
  unfold Pattern.crowdCost
  refine le_trans (mul_le_mul (show (n:ℝ)*(n-1)/2 ≤ (n:ℝ)^2 by nlinarith)
    (mul_le_mul hp (show exp 1 - 1 ≤ exp 1 by linarith)
      (by linarith) (by positivity))
    (mul_nonneg measureReal_nonneg (by linarith)) (sq_nonneg _)) ?_
  exact le_of_eq (by ring)

def fraction (α D : ℝ) := min 1 (α / (8*D*exp 1))

theorem fraction_bounds (hα : 0 < α) (hD : 0 < D) : fraction α D ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min one_pos (by positivity),min_le_left _ _⟩

theorem fraction_small (α : ℝ) (hD : 0 < D) : D * exp 1 * fraction α D ≤ α/8 := by
  have h := (le_div_iff₀ (show 0 < 8*D*exp 1 by positivity)).mp
    (show fraction α D ≤ α / (8*D*exp 1) from min_le_right _ _)
  linarith only [h]

def lowerConstant (α D : ℝ) := (α / 8 * fraction α D) / (16*1000^2)^3

theorem lowerConstant_pos (hα : 0 < α) (hD : 0 < D) : 0 < lowerConstant α D := by
  have := (fraction_bounds hα hD).1
  unfold lowerConstant
  positivity

theorem trade (P : Pattern (radius n)) (hα : 0 < α) (hD : 0 < D)
    (hp : (μ.prod μ).real P.enlarged ≤ D * r^2 / radius n^6)
    (hg : α/4*r ≤ s) (hq : (n:ℝ)*r = fraction α D * radius n ^ 6) :
    lowerConstant α D * log n ^ 3 ≤ (n:ℝ)*s - P.crowdCost μ n := by
  have hδ := (fraction_bounds hα hD).1
  have hR := radius_pos n
  have hc := crowd P hR hD hp n
  rw [hq,show D * exp 1 * (fraction α D * radius n ^ 6)^2 / radius n ^ 6 =
    (D * exp 1 * fraction α D) * (fraction α D * radius n ^ 6) by field_simp] at hc
  have hu := hc.trans (mul_le_mul_of_nonneg_right (fraction_small α hD) (by positivity))
  have hl := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)
  rw [← mul_assoc,mul_comm (n:ℝ),mul_assoc,hq] at hl
  refine le_trans (mul_le_mul_of_nonneg_left (cube_log n) (lowerConstant_pos hα hD).le) ?_
  unfold lowerConstant
  linarith only [hu,hl]

end Packets

end FengWangKac.Boltzmann
