import FengWangKac.BoltzmannPacketSplit

/-! # Uniform absorption of initial tails, exceptional collisions and short-time remainders -/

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

def tiny (R : ℝ) := exp (-20*1000^2*R^2)

theorem tiny_le (ht : t ∈ window R) : tiny R ≤ t * exp (-6*R^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht.1 (exp_pos _).le)
  rw [← exp_add,tiny,exp_le_exp]
  linarith only [sq_nonneg R]

def remainder (B M R t : ℝ) :=
  tiny R + t*(2*(M * exp (-40*R^2))*(B*R^2)) + B*R^2*t*√t

theorem remainder_bound (hB : 0 ≤ B) (hM : 0 ≤ M) (hr : 1 ≤ R)
    (ht : t ∈ window R) :
    remainder B M R t ≤ t * ((1+2*M*B+B)*R^2*exp (-6*R^2)) := by
  have hp := (time_bounds ht).1
  have hx := (tiny_le ht).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ hr (n := 2))) hp.le)
  have he : exp (-40*R^2) ≤ exp (-6*R^2) := exp_le_exp.mpr (by nlinarith)
  have hy := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t * 2 * M * B * R^2)
  have hz := mul_le_mul_of_nonneg_left (time_root ht) (by positivity : 0 ≤ B*R^2*t)
  unfold remainder
  linarith only [hx,hy,hz]

theorem negligible_remainder (hγ : VerySoft γ) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∀ᶠ R in atTop, ∀ t ∈ window R,
      remainder B M R t ≤ t * intensity γ R / R^6 := by
  filter_upwards [negligible hγ 8 (1+2*M*B+B) (by norm_num : (2:ℝ) < 6) one_pos,
    eventually_ge_atTop (1:ℝ)] with R h hr t ht
  rw [one_mul] at h
  refine (remainder_bound hB hM hr ht).trans ?_
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (time_bounds ht).1.le)

def errorCost (B R t G : ℝ) := tiny R + t*G + B*R^2*t*√t

theorem absorb (ht : t ∈ window R) (hx : remainder B M R t ≤ r)
    (hg : s ≤ 2*K + 2*(M * exp (-40*R^2))*(B*R^2)) :
    errorCost B R t s ≤ 2*t*K + r := by
  unfold errorCost
  unfold remainder at hx
  linarith only [hx,mul_le_mul_of_nonneg_left hg (time_bounds ht).1.le]

end Packets

end FengWangKac.Boltzmann
