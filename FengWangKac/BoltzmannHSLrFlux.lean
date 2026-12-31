import FengWangKac.BoltzmannHSLrFrame

/-! # The absolute variation and signed collision flux -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


def difference (f : Velocity → ℝ) (x : Event) :=
  product f f (after x) - product f f (before x)

/-- Unsymmetrized strong collision operator, defined by integration of the signed increment. -/
def flux (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  nested (full b γ) (difference f)

def fluxPrice (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  2 * Fisher.Temporal.cost γ (Fisher.cubicCap f) (Fisher.information f) *
    Appendix.ClassicalUpgrade.moment b

def dualPrice (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  Fisher.Temporal.Dual.unitCost γ (Fisher.cubicCap f) (Fisher.information f) *
    Appendix.ClassicalUpgrade.moment b

theorem difference_meas (hf : Measurable f) : Measurable (difference f) := by
  have hm : Measurable (product f f) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have ha : Measurable after := by
    rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
    exact measurable_fst.comp reversal.measurable
  exact (hm.comp ha).sub (hm.comp measurable_fst)

theorem flux_integrable (hi : Integrable (difference f) (full b γ).law) :
    Integrable (flux b γ f) := nested_int hi

theorem difference_eq (v : Velocity) (s : ℝ) (x : Spin) (hx : 0 < x.1) :
    difference f (eventAt v s x) = Decay.spinChange f v s x :=
  Decay.change_formula f v s hx

end Continuation.Viscosity
end FengWangKac.Boltzmann
