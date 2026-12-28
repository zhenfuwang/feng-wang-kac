import FengWangKac.BoltzmannCoercivePoint

/-! # Factoring the tail errors through an invariant Gaussian weight -/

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

def tailFactor (c C a A R : ℝ) :=
  (fraction c C a A)⁻¹ * C * exp (-(a/32)*R^2)

theorem tailFactor_pos (hf : TwoGaussians f c C a A) (R : ℝ) :
    0 < tailFactor c C a A R :=
  mul_pos (mul_pos (inv_pos.mpr (fraction_pos hf)) hf.upper_pos) (exp_pos _)

theorem penalty_le (hf : TwoGaussians f c C a A) (hR : 0 ≤ R) (hv : R ≤ ‖p.1‖) :
    penalty c C a A p ≤ tailFactor c C a A R * pairBell (a/32) p := by
  have he : R^2 ≤ energy p :=
    (pow_le_pow_left₀ hR hv 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [penalty,tailFactor,pairBell,pairBell,← mul_assoc,mul_assoc _ (exp _) (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (inv_pos.mpr (fraction_pos hf)) hf.upper_pos).le
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left he hf.decay.le]

def cost (f : Velocity → ℝ) (e : Event) :=
  speed (before e) * LongTime.dissipationDensity f e

def error (a : ℝ) (f g : Velocity → ℝ) (e : Event) :=
  pairBell a (before e) * sumContrast f g e

def majorant (c C a A R : ℝ) (f g : Velocity → ℝ) (e : Event) :=
  2*exp 2 * cost f e + 2*tailFactor c C a A R * error (a/32) f g e

theorem cost_nonneg (hf : PositiveDensity f) (e : Event) : 0 ≤ cost f e :=
  mul_nonneg (speed_nonneg _) (dissipation_positive hf _)

theorem majorant_nonneg (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (R : ℝ) (e : Event) : 0 ≤ majorant c C a A R f g e :=
  add_nonneg (mul_nonneg (by positivity) (cost_nonneg hp _))
    (mul_nonneg (mul_nonneg (by norm_num) (tailFactor_pos hf _).le)
      (mul_nonneg (exp_pos _).le (sum_nonneg hf hg _)))

end HardRelaxation

end FengWangKac.Boltzmann
