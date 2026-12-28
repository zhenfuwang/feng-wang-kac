import FengWangKac.BoltzmannCoerciveScale
import FengWangKac.BoltzmannCoerciveWeight

/-! # Smallness of Gaussian densities in the balanced sector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

def penalty (c C a A : ℝ) (p : Pair) :=
  (fraction c C a A)⁻¹ * (C * pairBell (a/16) p)

theorem penalty_pos (hf : TwoGaussians f c C a A) (p : Pair) :
    0 < penalty c C a A p :=
  mul_pos (inv_pos.mpr (fraction_pos hf)) (mul_pos hf.upper_pos (exp_pos _))

theorem small_gaussian (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hv : energy p/8 ≤ ‖v‖^2) :
    Small (2*logCost c C A * energy p) (fraction c C a A) (penalty c C a A p)
      (f v) (g v) := by
  apply linear_absorption (fraction_pos hf) (hf.pos _) (hg.pos _)
  · refine (mul_le_mul_of_nonneg_left (max_le (hf.upper v) (hg.upper v)) (exp_pos _).le).trans ?_
    rw [bell,mul_left_comm,← exp_add,pairBell]
    apply mul_le_mul_of_nonneg_left _ hf.upper_pos.le
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right (fraction_cost hf) (energy_nonneg p),
      mul_le_mul_of_nonneg_left hv hf.decay.le]
  linarith only [fraction_le c C a A,fraction_pos hf]

theorem max_le_penalty (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hv : energy p/8 ≤ ‖v‖^2) :
    max (f v) (g v) ≤ penalty c C a A p := by
  have h := small_gaussian hf hg hv
  refine (le_mul_of_one_le_left (le_max_of_le_left (hf.pos v).le)
    (one_le_exp_iff.mpr ?_)).trans h.exponential
  exact mul_nonneg (fraction_pos hf).le (mul_nonneg
    (mul_nonneg (by norm_num) hf.logCost_pos.le) (energy_nonneg _))

end HardRelaxation

end FengWangKac.Boltzmann
