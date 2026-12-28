import FengWangKac.BoltzmannLongClassicalRates
import FengWangKac.ContinuumIntegrability

/-! # The Imbert–Silvestre–Villani inequality on the sphere in rotation coordinates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Directions := Direction × Direction
abbrev directions : Measure Directions := surface.prod surface

/-- Rotation derivatives of the log profile. The radial component of
the gradient of an ambient extension drops out. -/
def angular (g : Velocity → ℝ) (e : Direction) :=
  cross (e : Velocity) (gradient g e)

def mismatch (a b : ℝ) := (a-b)^2/(a+b)

def contrast (g : Velocity → ℝ) (z : Directions) :=
  mismatch (exp (g z.1)) (exp (g z.2))

/-- The symmetrized density of the integrated iterated carré du champ.
The logarithmic profile is g, so the density on the sphere is exp g. -/
def iterated (g : Velocity → ℝ) (z : Directions) :=
  (exp (g z.1) + exp (g z.2))/4 * ‖angular g z.1 - angular g z.2‖^2

def circle (b : Angular) (H : Directions → ℝ) :=
  ∫⁻ z, ENNReal.ofReal (b (dot z.1 z.2)) * ENNReal.ofReal (H z) ∂directions

/-- The angular hypothesis in ISV (1.4), with even positive tests
parametrized by their logarithms. -/
def SphereGap (b : Angular) (Λ : ℝ) : Prop :=
  ∀ g : Velocity → ℝ, ContDiff ℝ 2 g → (∀ v, g (-v) = g v) →
    ENNReal.ofReal Λ * circle b (contrast g) ≤ circle b (iterated g)

theorem angular_continuous (hg : ContDiff ℝ 2 g) : Continuous (angular g) := by
  have hc : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp
      (hg.continuous_fderiv (by norm_num))
  exact Continuum.continuous_cross continuous_subtype_val (hc.comp continuous_subtype_val)

theorem angular_formula (g : Velocity → ℝ) (e d : Direction) :
    ⟪angular g e,angular g d⟫_ℝ =
      dot e d * ⟪gradient g e,gradient g d⟫_ℝ -
        ⟪(e:Velocity),gradient g d⟫_ℝ * ⟪gradient g e,(d:Velocity)⟫_ℝ :=
  cross_inner _ _ _ _

theorem angular_even (hg : ContDiff ℝ 2 g) (he : ∀ v, g (-v) = g v) (e : Direction) :
    angular g (-e) = angular g e := by
  have hd := hg.differentiable (by norm_num)
  have hh : fderiv ℝ g (-(e:Velocity)) = -fderiv ℝ g e := by
    have h₀ := (hd (-(e:Velocity))).hasFDerivAt.comp (e:Velocity)
      (hasFDerivAt_id (𝕜 := ℝ) (e:Velocity)).neg
    rw [show (g ∘ Neg.neg) = g from funext he] at h₀
    ext x
    have hv := DFunLike.congr_fun h₀.fderiv x
    simp at hv
    simp [hv]
  change cross (-(e:Velocity)) (gradient g (-(e:Velocity))) = _
  rw [gradient,hh,map_neg,map_neg,LinearMap.neg_apply,map_neg,neg_neg]
  rfl

end Fisher

end FengWangKac.Boltzmann
