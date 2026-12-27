import FengWangKac.BoltzmannQuadraticEvolution
import FengWangKac.BoltzmannExpTangent
import Mathlib.Analysis.Complex.RealDeriv

/-! # The Gaussian comparison characteristic function and its angular Taylor remainder -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

def gaussianWave (q : Velocity → ℝ) (ξ : Velocity) : ℂ := exp (-q ξ)

def gaussianError (q : Velocity → ℝ) (ξ : Velocity) (σ : Direction) :=
  splitProduct (gaussianWave q) (gaussianWave q) ξ σ - gaussianWave q ξ +
    splitDiff q ξ σ • gaussianWave q ξ

theorem gaussianWave_norm (q : Velocity → ℝ) (ξ : Velocity) :
    ‖gaussianWave q ξ‖ = exp (-q ξ) := Complex.norm_real _ |>.trans
  (Real.norm_of_nonneg (exp_pos _).le)

theorem gaussianWave_continuous (h : Continuous q) : Continuous (gaussianWave q) := by
  unfold gaussianWave
  fun_prop

theorem splitDiff_continuous (h : Continuous q) (ξ : Velocity) :
    Continuous (splitDiff q ξ) := by
  have hc := split_continuous ξ
  unfold splitDiff
  fun_prop

theorem splitProduct_continuous (h₁ : Continuous φ₁) (h₂ : Continuous φ₂) (ξ : Velocity) :
    Continuous (splitProduct φ₁ φ₂ ξ) := by
  have hc := split_continuous ξ
  unfold splitProduct
  fun_prop

theorem gaussianWave_split (q : Velocity → ℝ) (ξ : Velocity) (σ : Direction) :
    splitProduct (gaussianWave q) (gaussianWave q) ξ σ =
      (exp (-(q (splitFreq ξ σ).1 + q (splitFreq ξ σ).2)) : ℂ) := by
  rw [splitProduct,gaussianWave,gaussianWave,← Complex.ofReal_mul,← exp_add,neg_add]

theorem gaussianError_norm (h : ∀ z, a*‖z‖^2/2 ≤ q z) (ξ : Velocity) (σ : Direction) :
    ‖gaussianError q ξ σ‖ ≤ exp (-(a*‖ξ‖^2/2)) * (splitDiff q ξ σ)^2 := by
  have hy : a*‖ξ‖^2/2 ≤ q (splitFreq ξ σ).1 + q (splitFreq ξ σ).2 := by
    rw [← split_energy ξ σ,mul_add,add_div]
    exact add_le_add (h _) (h _)
  rw [gaussianError,gaussianWave_split,gaussianWave,Complex.real_smul,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
  rw [mul_comm (splitDiff q ξ σ)]
  exact exp_second_error (h ξ) hy

def comparison (b : Angular) (a : ℝ) (μ : Measure Velocity) (t : ℝ) :=
  gaussianWave (quadraticProfile b a μ t)

theorem comparison_floor (b : Angular) (a : ℝ) (μ : Measure Velocity) (ht : 0 ≤ t)
    (ξ : Velocity) : ‖comparison b a μ t ξ‖ ≤ exp (-(a*‖ξ‖^2/2)) := by
  rw [comparison,gaussianWave_norm]
  exact exp_le_exp.mpr (neg_le_neg (quadratic_floor b a μ ht ξ))

theorem comparison_norm (b : Angular) (ha : 0 ≤ a) (μ : Measure Velocity) (ht : 0 ≤ t)
    (ξ : Velocity) : ‖comparison b a μ t ξ‖ ≤ 1 :=
  (comparison_floor b a μ ht ξ).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end FengWangKac.Boltzmann
