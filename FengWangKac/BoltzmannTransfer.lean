import FengWangKac.BoltzmannTwoGaussians
import FengWangKac.RenyiGaussian

/-! # Switching product references with a square-root error in one-particle distance -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}

theorem TwoGaussians.profile (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hc : l ≤ c) (ha : l ≤ a) (hC : C ≤ L) (hA : A ≤ L) :
    GaussianProfile l L f := by
  refine ⟨hf,ae_of_all _ fun v => le_trans ?_ (h.lower v),
    ae_of_all _ fun v => (h.upper v).trans ?_⟩
  · exact mul_le_mul hc (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hA) (sq_nonneg _))) (exp_pos _).le h.lower_pos.le
  exact mul_le_mul hC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg ha) (sq_nonneg _))) (exp_pos _).le (h.upper_pos.le.trans hC)

def transferFactor (l L : ℝ) := 1 + 1 / renyiIncrement l L

theorem transferFactor_one (hl : 0 < l) (hL : 0 < L) : 1 ≤ transferFactor l L :=
  le_add_of_nonneg_right (div_nonneg zero_le_one (renyiIncrement_pos hl hL).le)

theorem entropy_transfer (hl : 0 < l) (hL : 0 < L) (hn : 0 < n)
    (hf : GaussianProfile l L f) (hg : GaussianProfile l L g)
    (hF : EntropyPair F (tensorDensity f)) :
    EntropyPair F (tensorDensity g) ∧
    normalizedEntropy F (tensorDensity g) ≤ transferFactor l L *
      normalizedEntropy F (tensorDensity f) + renyiPowerConstant l L * √(velocityL1 f g) := by
  have hr := renyiIncrement_pos hl hL
  obtain ⟨hi,he⟩ := entropy_change_of_reference hn hr hf.toPositiveDensity hg.toPositiveDensity
    (renyiIntegrable hl hL hf hg) hF
  have hp := renyiDivergence_nonneg hr hg.toPositiveDensity hf.toPositiveDensity
    (renyiIntegrable hl hL hg hf)
  rw [sqrt_eq_rpow]
  exact ⟨hi,he.trans (add_le_add le_rfl
    ((le_add_of_nonneg_right hp).trans (renyi_power_bound hl hL hf hg)))⟩

theorem sqrt_relaxation (hD : 0 ≤ D) (he : velocityL1 f g ≤ D * exp (-δ*t)) :
    √(velocityL1 f g) ≤ √D * exp (-(δ/2)*t) := by
  refine (sqrt_le_sqrt he).trans_eq ?_
  rw [Real.sqrt_mul hD,show -δ*t = -(δ/2)*t + -(δ/2)*t by ring,exp_add,← sq,
    sqrt_sq (exp_pos _).le]

end FengWangKac.Boltzmann
