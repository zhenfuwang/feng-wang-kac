import FengWangKac.BoltzmannTransfer
import FengWangKac.BoltzmannContraction
import FengWangKac.BoltzmannProfileEntropy

/-! # Large-time comparison from exponential relaxation of the one-particle law -/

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

/-- These are the equilibrium and relaxation inputs for the uniform transfer. -/
structure ExponentialRelaxation (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ)
    (d M l L D δ : ℝ) : Prop where
  equilibrium : Equilibrium g
  density : PositiveDensity g
  measurable : Measurable g
  bounds : TwoGaussians g d M l L
  amplitude : 0 ≤ D
  rate : 0 < δ
  distance : ∀ t, 0 ≤ t → velocityL1 (u t) g ≤ D * exp (-δ*t)

def lateFactor (l L D : ℝ) :=
  let p := transferFactor l L
  max (p*p) ((p+1)*renyiPowerConstant l L * √D)

theorem lateFactor_one (hl : 0 < l) (hL : 0 < L) (D : ℝ) : 1 ≤ lateFactor l L D :=
  (one_le_mul_of_one_le_of_one_le (transferFactor_one hl hL)
    (transferFactor_one hl hL)).trans (le_max_left _ _)

theorem late_time_comparison (hl : 0 < l) (hL : 0 < L) (hD : 0 ≤ D)
    (hδ : 0 < δ) (hn : 0 < n) (hst : s ≤ t)
    (hs : GaussianProfile l L (u s)) (ht : GaussianProfile l L (u t))
    (hg : GaussianProfile l L g)
    (has : velocityL1 (u s) g ≤ D * exp (-δ*s)) (hat : velocityL1 (u t) g ≤ D * exp (-δ*t))
    (hi : EntropyPair F (tensorDensity (u s))) (hj : EntropyPair G (tensorDensity (u t)))
    (hc : EntropyPair F (tensorDensity g) → EntropyPair G (tensorDensity g) →
      normalizedEntropy G (tensorDensity g) ≤ normalizedEntropy F (tensorDensity g)) :
    normalizedEntropy G (tensorDensity (u t)) ≤
      lateFactor l L D * normalizedEntropy F (tensorDensity (u s)) +
      lateFactor l L D * exp (-(δ/2)*s) := by
  obtain ⟨h₁,h₂⟩ := entropy_transfer hl hL hn hs hg hi
  have h₃ := (entropy_transfer hl hL hn ht hg hj).1
  have h₄ := (entropy_transfer hl hL hn hg ht h₃).2
  rw [velocityL1_comm g] at h₄
  have h₅ := (sqrt_relaxation hD hat).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr (half_pos hδ).le)))
    (sqrt_nonneg _))
  have hp := (renyiPowerConstant_pos hl hL).le
  have hq := zero_le_one.trans (transferFactor_one hl hL)
  have h₆ := (hc h₁ h₃).trans (h₂.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sqrt_relaxation hD has) hp)))
  refine (h₄.trans (add_le_add (mul_le_mul_of_nonneg_left h₆ hq)
    (mul_le_mul_of_nonneg_left h₅ hp))).trans ?_
  let p := transferFactor l L
  have h₇ : p*p ≤ lateFactor l L D := le_max_left _ _
  have h₈ : (p+1)*renyiPowerConstant l L*√D ≤ lateFactor l L D := le_max_right _ _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h₇ hi.entropy_nonneg)
    (mul_le_mul_of_nonneg_right h₈ (exp_pos _).le))
  unfold p
  exact le_of_eq (by ring)

end FengWangKac.Boltzmann
