import FengWangKac.BoltzmannCenterCost
import FengWangKac.BoltzmannHSLCap

/-! # Cap-localized angular Fisher densities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


def rawTarget (f : Velocity → ℝ) (S : Shell) (e : Direction) :=
  product f f (atDirection S e) *
    ‖cross (e:Velocity) (logGradient f (atDirection S e).1)‖^2

def rawRest (f : Velocity → ℝ) (S : Shell) (δ : ℝ) (e : Direction) :=
  product f f (atDirection S e) * (δ^2 * ‖logGradient f (atDirection S e).1‖^2 +
    ‖logGradient f (atDirection S e).2‖^2 + 1/(δ*(S.2:ℝ))^2)

def target (f : Velocity → ℝ) (S : Shell) (v₀ : Velocity) (δ : ℝ) :=
  {e : Direction | (atDirection S e).1 ∈ closedBall v₀ δ}.indicator (rawTarget f S)

def rest (f : Velocity → ℝ) (S : Shell) (v₀ : Velocity) (δ : ℝ) :=
  {e : Direction | (atDirection S e).1 ∈ closedBall v₀ ((1+(S.2:ℝ))*δ)}.indicator
    (rawRest f S δ)

def cost (f : Velocity → ℝ) (S : Shell) (Z : Velocity) (δ : ℝ) (e : Direction) :=
  product f f (atDirection S e) * (‖parallel f (atDirection S e) - Z‖^2 +
    δ^2 * ‖logGradient f (atDirection S e).1‖^2 +
    ‖logGradient f (atDirection S e).2‖^2 + 1/(δ*(S.2:ℝ))^2)

end Fisher.LocalCap
end FengWangKac.Boltzmann
