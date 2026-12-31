import FengWangKac.BoltzmannHSLzAngular

/-! # Two spatial radii for the localized angular Fisher estimate -/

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


def twoRaw (f : Velocity → ℝ) (S : Shell) (δ : ℝ) (e : Direction) :=
  product f f (atDirection S e) * (δ^2 * ‖logGradient f (atDirection S e).1‖^2 +
    ‖logGradient f (atDirection S e).2‖^2)

def twoWide (f : Velocity → ℝ) (S : Shell) (v₀ : Velocity) (δ : ℝ) :=
  {e : Direction | (atDirection S e).1 ∈ closedBall v₀ ((1+(S.2:ℝ))*δ)}.indicator
    (twoRaw f S δ)

def twoSmall (f : Velocity → ℝ) (S : Shell) (v₀ : Velocity) (δ : ℝ) :=
  {e : Direction | (atDirection S e).1 ∈ closedBall v₀ (δ^2)}.indicator
    (fun e => product f f (atDirection S e) * (1/(δ^3 * (S.2:ℝ)^2)))

def twoRest (f : Velocity → ℝ) (S : Shell) (v₀ : Velocity) (δ : ℝ) (e : Direction) :=
  twoWide f S v₀ δ e + twoSmall f S v₀ δ e +
    product f f (atDirection S e) * (δ^4 / (S.2:ℝ)^2)

/-- The singular inverse power of the angular radius is charged only to the
mass in the smaller velocity ball. -/
def TwoCapBound (b : Angular) (ν₀ K : ℝ) : Prop :=
  ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
    ∀ δ ∈ Ioc (0:ℝ) (1/4), ∀ S : Shell, ∀ v₀ : Velocity,
    (∫⁻ e, ENNReal.ofReal (target f S v₀ (δ^2) e) ∂surface) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀) * Fisher.circle b (sectionAt (Center.cost f) S) +
        ∫⁻ e, ENNReal.ofReal (twoRest f S v₀ δ e) ∂surface)

end Fisher.LocalCap
end FengWangKac.Boltzmann
