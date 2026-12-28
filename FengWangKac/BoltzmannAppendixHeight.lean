import FengWangKac.BoltzmannAppendixUniformGaussian

/-! # The positive logarithmic weight at a derivative maximum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

/-- The offset depends only on the upper Gaussian. -/
def level (C s : ℝ) := 1 + s + log C

def height (C s : ℝ) (f : Velocity → ℝ) (v : Velocity) := level C s - log (f v)

def heightCost (c C s A : ℝ) := |level C s - log c| + A

structure Weight (f : Velocity → ℝ) (c C s A : ℝ) : Prop where
  bounds : TwoGaussians f c C s A
  smooth : ContDiff ℝ 2 f

theorem Weight.pos (h : Weight f c C s A) (v : Velocity) : 0 < f v :=
  lt_of_lt_of_le (mul_pos h.bounds.lower_pos (exp_pos _)) (h.bounds.lower v)

theorem Weight.cost (h : Weight f c C s A) : 0 < heightCost c C s A :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) h.bounds.exponent

theorem Weight.lower (h : Weight f c C s A) (v : Velocity) :
    1 + s * bracket v ^ 2 ≤ height C s f v := by
  have he := Real.log_le_log (h.pos v) (h.bounds.upper v)
  rw [bell,Real.log_mul h.bounds.upper_pos.ne' (exp_pos _).ne',Real.log_exp] at he
  rw [height,level,bracket_sq]
  linarith

theorem Weight.one (h : Weight f c C s A) (v : Velocity) : 1 ≤ height C s f v :=
  (le_add_of_nonneg_right (mul_nonneg h.bounds.decay.le (sq_nonneg _))).trans (h.lower v)

theorem Weight.positive (h : Weight f c C s A) (v : Velocity) : 0 < height C s f v :=
  zero_lt_one.trans_le (h.one v)

theorem Weight.coercive (h : Weight f c C s A) (v : Velocity) :
    s * bracket v ^ 2 ≤ height C s f v :=
  (le_add_of_nonneg_left zero_le_one).trans (h.lower v)

theorem Weight.upper (h : Weight f c C s A) (v : Velocity) :
    height C s f v ≤ heightCost c C s A * bracket v ^ 2 := by
  have he := Real.log_le_log (show 0 < bell c A v from
    mul_pos h.bounds.lower_pos (exp_pos _)) (h.bounds.lower v)
  rw [bell,Real.log_mul h.bounds.lower_pos.ne' (exp_pos _).ne',Real.log_exp] at he
  rw [height,heightCost,bracket_sq]
  linarith only [he,h.bounds.exponent,le_abs_self (level C s - log c),
    mul_nonneg (abs_nonneg (level C s - log c)) (sq_nonneg ‖v‖)]

theorem height_sub {v w : Velocity} (hp : 0 < f v) (hq : 0 < f w) :
    height C s f w - height C s f v = -log (f w / f v) := by
  rw [height,height,Real.log_div hq.ne' hp.ne']
  ring

theorem Weight.pair (h : Weight f c C s A) (v y z : Velocity) :
    height C s f y + height C s f z - height C s f v =
      level C s - log (f y * f z / f v) := by
  rw [height,height,height,Real.log_div (mul_pos (h.pos y) (h.pos z)).ne' (h.pos v).ne',
    Real.log_mul (h.pos y).ne' (h.pos z).ne']
  ring

end Regularized
end Appendix

end FengWangKac.Boltzmann
