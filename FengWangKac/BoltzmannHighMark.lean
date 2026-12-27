import FengWangKac.BoltzmannBandSquare

/-! # High-energy particles, pair geometry and one-particle exponential tails -/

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

def highMark (m : ℝ) (v : Velocity) : ℝ := if m ≤ 4*linearEnergy v then 1 else 0

def eitherMark (m : ℝ) (p : Pair) := highMark m p.1 + highMark m p.2

def bothMark (m : ℝ) (p : Pair) := highMark m p.1 * highMark m p.2

@[fun_prop] theorem measurable_highMark (m : ℝ) : Measurable (highMark m) :=
  Measurable.ite (measurableSet_le measurable_const (by unfold linearEnergy; fun_prop))
    measurable_const measurable_const

theorem highMark_range (m : ℝ) (v : Velocity) : highMark m v ∈ Icc (0:ℝ) 1 := by
  unfold highMark
  split <;> simp

theorem highMark_nonneg (m : ℝ) (v : Velocity) : 0 ≤ highMark m v := (highMark_range _ _).1

theorem eitherMark_nonneg (m : ℝ) (p : Pair) : 0 ≤ eitherMark m p :=
  add_nonneg (highMark_nonneg _ _) (highMark_nonneg _ _)

theorem bothMark_nonneg (m : ℝ) (p : Pair) : 0 ≤ bothMark m p :=
  mul_nonneg (highMark_nonneg _ _) (highMark_nonneg _ _)

theorem highMark_energy (m : ℝ) (v : Velocity) :
    m * highMark m v ≤ 4*linearEnergy v := by
  unfold highMark
  split
  · rwa [mul_one]
  rw [mul_zero,linearEnergy]
  positivity

theorem eitherMark_one (hp : m ≤ pairSize p) : 1 ≤ eitherMark m p := by
  by_cases hv : m ≤ 4*linearEnergy p.1
  · rw [eitherMark,highMark,if_pos hv]
    exact le_add_of_nonneg_right (highMark_nonneg _ _)
  have hw : m ≤ 4*linearEnergy p.2 := by
    unfold pairSize energy at hp
    unfold linearEnergy at hv ⊢
    linarith [sq_nonneg ‖p.1‖,sq_nonneg ‖p.2‖]
  unfold eitherMark
  rw [show highMark m p.2 = 1 from if_pos hw]
  exact le_add_of_nonneg_left (highMark_nonneg _ _)

theorem bothMark_one (hp : m ≤ pairSize p) (hr : 64*speed p^2 ≤ m) :
    bothMark m p = 1 := by
  have hv := (shift_bounds p.1 p.2).1
  have hw := (shift_bounds p.2 p.1).1
  rw [norm_sub_rev] at hw
  unfold speed relative at hr
  unfold pairSize energy at hp
  have he : m ≤ 4*linearEnergy p.1 := by
    unfold linearEnergy
    linarith only [hp,hr,hw,sq_nonneg ‖p.1‖]
  have he' : m ≤ 4*linearEnergy p.2 := by
    unfold linearEnergy
    linarith only [hp,hr,hv,sq_nonneg ‖p.2‖]
  rw [bothMark,highMark,if_pos he,highMark,if_pos he',one_mul]

def bandTail (δ m : ℝ) := exp (-(δ*m))

theorem bandTail_pos (δ m : ℝ) : 0 < bandTail δ m := exp_pos _

theorem bandTail_le (hδ : 0 < δ) (hm : 1 ≤ m) : bandTail δ m ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ.le (zero_le_one.trans hm)))

theorem TwoGaussians.high_mark (hg : TwoGaussians f c C a A) (hf : PositiveDensity f) (m : ℝ) :
    Expected (hf.law : Measure Velocity) (highMark m) (linearMoment C a * bandTail (a/128) m ^ 16) := by
  have hx := hg.linear_moment hf
  have he : Expected (hf.law : Measure Velocity) (fun v => exp (a/2*linearEnergy v))
      (linearMoment C a) := ⟨hx.finite,hx.moment⟩
  rw [mul_comm]
  refine (he.scale (show 0 ≤ bandTail (a/128) m ^ 16 by positivity)).mono (measurable_highMark m)
    (highMark_nonneg _) ?_
  intro v
  unfold highMark
  split
  · next h =>
    rw [bandTail,← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h hg.decay.le]
  positivity

end FengWangKac.Boltzmann
