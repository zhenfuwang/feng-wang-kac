import FengWangKac.BoltzmannWeightedDissTime

/-! # An exact cubic norm in the weighted Fisher production error -/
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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted
namespace CubicCharge
variable {γ₀ : ℝ}

def fullMean (γ : ℝ) (f : Velocity → ℝ) :=
  Relaxation.moment (2*(j₀+1)) f + Relaxation.radialCost (reduced γ) (∫ v, f v^3)

theorem partner_expected (hf : Datum f C a L) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (partnerPrice j₀ γ f v) (fullMean j₀ γ f) := by
  have hh : Expected volume (Relaxation.weight (2*(j₀+1)) f) (Relaxation.moment (2*(j₀+1)) f) :=
    ⟨Relaxation.weight_int hf.slice (by omega),le_rfl⟩
  have hB : Expected volume (fun z => f z^3) (∫ v, f v^3) :=
    ⟨(cubic_of_energy hf.slice ⟨amplitude_energy_int hf.slice,le_rfl⟩).integrable,le_rfl⟩
  exact hh.add (Relaxation.singular_mean hf.density hf.smooth.continuous.measurable
    (reduced_soft hγ) hB v)

theorem portion_exp (hf : Datum f C a L) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (fun w => portion j₀ γ f (v,w)) ((factor j₀)*scoreAmount j₀ f v * fullMean j₀ γ f) := by
  have hk := (factor_pos j₀)
  have hn := scoreAmount_nonneg j₀ hf.density v
  refine ((partner_expected j₀ hf hγ v).scale (show 0 ≤ (factor j₀) * scoreAmount j₀ f v by positivity)).mono
    ((portion_meas j₀ hf _).comp measurable_prodMk_left)
    (fun w => portion_nonneg j₀ hf.density (v,w) _) ?_
  intro w
  have he := mul_le_mul_of_nonneg_right (partner_pointwise j₀ hf.density hγ v w)
    (mul_nonneg (hf.density.pos v).le (sq_nonneg ‖logGradient f v‖))
  simp only [portion,scoreAmount,product]
  linarith only [he]

theorem total_cost (hf : Datum f C a L) (hγ : VerySoft γ) :
    (∫ p, Weighted.weightedCost f (penalty j₀) γ p) ≤ (2 * factor j₀) * fullMean j₀ γ f * info j₀ f := by
  have hi := portion_int j₀ hf hγ
  have hj : Integrable (fun p : Pair => portion j₀ γ f p.swap) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hi
  have hs : (∫ p : Pair, portion j₀ γ f p.swap) = ∫ p : Pair, portion j₀ γ f p :=
    integral_preserving Measure.measurePreserving_swap hi.aestronglyMeasurable
  have h₁ : (∫ p, portion j₀ γ f p) ≤ (factor j₀) * info j₀ f * fullMean j₀ γ f := by
    rw [Measure.volume_eq_prod,integral_prod _ hi]
    have he := integral_mono hi.integral_prod_left
      (((scoreAmount_int j₀ hf).const_mul (factor j₀)).mul_const (fullMean j₀ γ f))
      (fun v => (portion_exp j₀ hf hγ v).le)
    rwa [integral_mul_const,integral_const_mul,scoreAmount_eq j₀ hf] at he
  simp_rw [(split_cost j₀)]
  rw [integral_add hi hj,hs]
  linarith

end CubicCharge
end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
