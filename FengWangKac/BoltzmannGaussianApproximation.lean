import FengWangKac.BoltzmannWildDensity
import FengWangKac.BoltzmannTransformLimit

/-! # Testing a Gaussian dominated approximation of positive densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

def velocityLaw (f : Velocity → ℝ) : Measure Velocity :=
  volume.withDensity (fun v => ENNReal.ofReal (f v))

theorem velocityLaw_prob (hf : PositiveDensity f) : IsProbabilityMeasure (velocityLaw f) :=
  inferInstanceAs (IsProbabilityMeasure (hf.law : Measure Velocity))

theorem velocityLaw_integral (hf : PositiveDensity f) (ψ : Velocity → ℝ) :
    (∫ v, ψ v ∂velocityLaw f) = ∫ v, ψ v * f v := hf.integral_law ψ

structure GaussianApproximation (u : ℝ → Velocity → ℝ) (f : Velocity → ℝ)
    (c C a A : ℝ) : Prop where
  limit : ∀ v, Tendsto (fun ε => u ε v) (𝓝[>] (0:ℝ)) (𝓝 (f v))
  approx : ∀ᶠ ε in 𝓝[>] (0:ℝ), PositiveDensity (u ε) ∧ TwoGaussians (u ε) c C a A

namespace GaussianApproximation

theorem bounds (h : GaussianApproximation u f c C a A) : TwoGaussians f c C a A := by
  obtain ⟨_,_,g⟩ := h.approx.exists
  refine ⟨g.lower_pos,g.upper_pos,g.decay,g.exponent,fun v => ?_, fun v => ?_⟩
  · exact ge_of_tendsto (h.limit v) (h.approx.mono fun _ hε => hε.2.lower v)
  · exact le_of_tendsto (h.limit v) (h.approx.mono fun _ hε => hε.2.upper v)

theorem density (h : GaussianApproximation u f c C a A) : PositiveDensity f := by
  refine ⟨h.bounds.pos,?_⟩
  have hi : Integrable (bell C a) := (gaussian_integrable_velocity h.bounds.decay).const_mul C
  have hl : Tendsto (fun ε => ∫ v, u ε v) (𝓝[>] (0:ℝ)) (𝓝 (∫ v, f v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi
      (ae_of_all _ h.limit)
    · exact h.approx.mono fun _ he => he.1.integrable.aestronglyMeasurable
    filter_upwards [h.approx] with ε he
    filter_upwards with v
    rw [Real.norm_of_nonneg (he.1.pos v).le]
    exact he.2.upper v
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr'
    (h.approx.mono fun _ he => he.1.mass.symm))

theorem test (h : GaussianApproximation u f c C a A) (hm : Measurable ψ)
    (hi : Integrable (fun v => ψ v * bell C a v)) :
    Tendsto (fun ε => ∫ v, ψ v ∂velocityLaw (u ε)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, ψ v ∂velocityLaw f)) := by
  rw [velocityLaw_integral h.density]
  refine Tendsto.congr' (f₁ := fun ε => ∫ v, ψ v * u ε v)
    (h.approx.mono fun _ he => (velocityLaw_integral he.1 ψ).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm
    (ae_of_all _ fun v => (h.limit v).const_mul (ψ v))
  · exact h.approx.mono fun _ he => hm.aestronglyMeasurable.mul
      he.1.integrable.aestronglyMeasurable
  filter_upwards [h.approx] with ε he
  filter_upwards with v
  simp only [norm_mul,Real.norm_of_nonneg (he.1.pos v).le]
  exact mul_le_mul_of_nonneg_left ((he.2.upper v).trans (le_abs_self _)) (norm_nonneg _)

end GaussianApproximation

end FengWangKac.Boltzmann
