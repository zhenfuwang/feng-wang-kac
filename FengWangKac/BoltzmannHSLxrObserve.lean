import FengWangKac.BoltzmannHSLxqVariation

/-! # Bounded nonnegative tests and one-site Fisher controls -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

/-- A one-site law with a recorded Fisher bound and a finite fourth moment.
No upper or lower Gaussian estimate is imposed. -/
structure Control where
  f : Velocity → ℝ
  J : ℝ
  site : Site f J 2

def Control.cost (a : Control) := siteCost a.f a.J 2

theorem Control.nonneg (a : Control) : 0 ≤ a.cost :=
  (by positivity : 0 ≤ 1+a.J^2).trans a.site.level_le

theorem Control.fisher (a : Control) : FisherBound a.f a.J := a.site.fisher

/-- Each observable has bounded range and a Lipschitz constant. These
constants may vary with the observable. -/
structure Observable where
  ψ : Velocity → ℝ
  K : ℝ
  M : ℝ
  regular : SmoothProbe ψ K M

theorem Observable.nonneg (p : Observable) : 0 ≤ p.M :=
  (p.regular.range 0).1.trans (p.regular.range 0).2

theorem Observable.bound (p : Observable) (v : Velocity) : ‖p.ψ v‖ ≤ p.M := by
  rw [Real.norm_of_nonneg (p.regular.range _).1]
  exact (p.regular.range _).2

theorem Observable.int (p : Observable) (hf : Density f) :
    Integrable (fun v => p.ψ v * f v) := by
  exact hf.integrable.bdd_mul p.regular.meas.aestronglyMeasurable ⟨p.M,p.bound⟩

theorem Observable.bound_scalar (p : Observable) (hf : Density f) : ‖scalar p.ψ f‖ ≤ p.M := by
  obtain ⟨he,hh⟩ := p.regular.scalar_range hf
  rwa [Real.norm_of_nonneg he]

theorem Observable.compare (p : Observable) (hf : Density f) (hg : Density g) :
    ‖scalar p.ψ f - scalar p.ψ g‖ ≤ p.M * velocityL1 f g := by
  rw [scalar,scalar,← integral_sub (p.int hf) (p.int hg),velocityL1,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hf.integrable.sub hg.integrable).abs.const_mul _) ?_
  filter_upwards with v
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (f v-g v)]
  exact mul_le_mul_of_nonneg_right (p.bound v) (abs_nonneg _)

end Transport
end FengWangKac.Boltzmann
