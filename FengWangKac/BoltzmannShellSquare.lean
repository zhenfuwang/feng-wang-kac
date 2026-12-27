import FengWangKac.BoltzmannShellKernel

/-! # Pointwise and integrated squared kernel bounds on a shell -/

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
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

def shellSquare (m L B : ℝ) := 3 * shellFactor m L B ^ 2
def projectionSquare (a m L B : ℝ) := 6 * projectionFactor a m L B ^ 2

theorem shellSquare_nonneg (m L B : ℝ) : 0 ≤ shellSquare m L B :=
  mul_nonneg (by norm_num) (sq_nonneg _)

theorem projectionSquare_nonneg (a m L B : ℝ) : 0 ≤ projectionSquare a m L B :=
  mul_nonneg (by norm_num) (sq_nonneg _)

theorem three_squares (x y z : ℝ) : (x-y-z)^2 ≤ 3*x^2 + 3*y^2 + 3*z^2 := by
  linarith only [sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (y-z)]

theorem SoftPart.centered_square_of_input (h : SoftPart b γ W K) (hs : OnShell W ρ)
    (hf : ShellInput W b f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1) (p : Pair) :
    centered W f p ^ 2 ≤ shellSquare m L b.betaTwo / ρ^2 * closePair ρ p +
      projectionSquare a m L b.betaTwo * ρ^4 := by
  have hx := pow_le_pow_left₀ (abs_nonneg _) (h.shell_kernel_of_input hs hf hr hu p) 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) (h.projection_near_of_input hs.1 hf hr hu p.1) 2
  have hz := pow_le_pow_left₀ (abs_nonneg _) (h.projection_near_of_input hs.1 hf hr hu p.2) 2
  rw [sq_abs,mul_pow,div_pow,closePair_sq] at hx
  rw [sq_abs] at hy hz
  unfold centered shellSquare projectionSquare
  refine (three_squares _ _ _).trans ?_
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx,hy,hz]

def shellVariance (a m L B : ℝ) :=
  shellSquare m L B * ballFactor a L + projectionSquare a m L B

theorem shellVariance_nonneg (ha : 0 < a) (hL : 0 < L) (m B : ℝ) :
    0 ≤ shellVariance a m L B :=
  add_nonneg (mul_nonneg (shellSquare_nonneg _ _ _) (ballFactor_pos ha hL).le)
    (projectionSquare_nonneg _ _ _ _)

theorem SoftPart.shell_row_of_input (h : SoftPart b γ W K) (hs : OnShell W ρ)
    (hf : ShellInput W b f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1) (v : Velocity) :
    Expected (hf.density.law : Measure Velocity) (fun w => centered W f (v,w)^2)
      (shellVariance a m L b.betaTwo * ρ) := by
  have hm := (measurable_centered hf.density hf.continuous.measurable W).comp
    (measurable_const (a := v) |>.prodMk measurable_id)
  have hi := (hf.ball hr.le v).scale (div_nonneg
    (shellSquare_nonneg m L b.betaTwo) (sq_nonneg ρ))
  have hj := hi.add (Expected.const (hf.density.law : Measure Velocity)
    (projectionSquare a m L b.betaTwo * ρ^4))
  refine (hj.mono (hm.pow_const (2:ℕ)) (fun _ => sq_nonneg _)
    (fun w => h.centered_square_of_input hs hf hr hu (v,w))).trans ?_
  rw [shellVariance,add_mul]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one hr.le hu (by norm_num : (4:ℕ) ≠ 0)) (projectionSquare_nonneg _ _ _ _))
  field_simp

theorem SoftPart.centered_square (h : SoftPart b γ W K) (hs : OnShell W ρ)
    (hf : RegularSlice f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1) (p : Pair) :
    centered W f p ^ 2 ≤ shellSquare m L b.betaTwo / ρ^2 * closePair ρ p +
      projectionSquare a m L b.betaTwo * ρ^4 :=
  SoftPart.centered_square_of_input h hs (hf.shellInput h) hr hu p

theorem SoftPart.shell_row (h : SoftPart b γ W K) (hs : OnShell W ρ)
    (hf : RegularSlice f a m L) (hr : 0 < ρ) (hu : ρ ≤ 1) (v : Velocity) :
    Expected (hf.density.law : Measure Velocity) (fun w => centered W f (v,w)^2)
      (shellVariance a m L b.betaTwo * ρ) :=
  SoftPart.shell_row_of_input h hs (hf.shellInput h) hr hu v

end FengWangKac.Boltzmann
