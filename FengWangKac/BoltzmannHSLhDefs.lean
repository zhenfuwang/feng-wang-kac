import FengWangKac.BoltzmannHSUcGaussian
import FengWangKac.BoltzmannMorreyCriterion
import FengWangKac.BoltzmannHSLzDensity
import Mathlib.Analysis.Calculus.Rademacher

/-! # Diagonal clipped Hessian moment on stopped logarithmic slices -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


def axis (f : Velocity → ℝ) (i : Fin 3) (v : Velocity) :=
  fderiv ℝ (logDensity f) v (basis i)

def clip (f : Velocity → ℝ) (i : Fin 3) (v : Velocity) :=
  max (-(fderiv ℝ (axis f i) v (basis i))) 0

def price (f : Velocity → ℝ) (p : ℝ) (i : Fin 3) (v : Velocity) :=
  f v * clip f i v ^ p

def Uniform (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (T p : ℝ) : Prop :=
  ∃ K : ℝ, ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
    τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
    ∀ t ∈ Icc 0 τ, ∀ i : Fin 3, Expected volume (price (u t) p i) K

end Fisher.Clipped
end FengWangKac.Boltzmann
