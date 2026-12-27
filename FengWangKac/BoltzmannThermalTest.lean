import FengWangKac.BoltzmannMaxwellEnvelope

/-! # Convergence for all tests integrable against the dominating Gaussian -/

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

theorem velocityLaw_integrable (hf : PositiveDensity f) :
    Integrable ψ (velocityLaw f) ↔ Integrable (fun v => ψ v * f v) := by
  rw [velocityLaw,integrable_withDensity_iff_integrable_smul₀'
    hf.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.pos _).le,smul_eq_mul,mul_comm]

theorem thermal_bell_integrable (ha : 0 < a) (hi : Integrable ψ (thermalLaw ha)) (C : ℝ) :
    Integrable (fun v => ψ v * bell C (1/(2*a)) v) := by
  have hp := (velocityLaw_integrable (thermal_density ha 0)).mp hi
  refine (hp.const_mul (C/thermalScale a)).congr ?_
  filter_upwards with v
  have hx := thermalScale_pos ha
  rw [thermal,sub_zero,bell,bell]
  field_simp

theorem GaussianApproximation.thermal (ha : 0 < a)
    (h : GaussianApproximation u f c C (1/(2*a)) A)
    (hm : Measurable ψ) (hi : Integrable ψ (thermalLaw ha)) :
    Tendsto (fun ε => ∫ v, ψ v ∂velocityLaw (u ε)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, ψ v ∂velocityLaw f)) :=
  h.test hm (thermal_bell_integrable ha hi C)

theorem TwoGaussians.thermal_test (ha : 0 < a) (h : TwoGaussians f c C (1/(2*a)) A)
    (hf : PositiveDensity f) (hm : Measurable ψ) (hi : Integrable ψ (thermalLaw ha)) :
    Integrable ψ (velocityLaw f) := by
  rw [velocityLaw_integrable hf]
  refine (thermal_bell_integrable ha hi C).mono
    (hm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
  filter_upwards with v
  simp only [norm_mul,Real.norm_of_nonneg (hf.pos v).le]
  exact mul_le_mul_of_nonneg_left ((h.upper v).trans (le_abs_self _)) (norm_nonneg _)

theorem GaussianApproximation.laplace (ha : 0 < a)
    (h : GaussianApproximation u f c C (1/(2*a)) A)
    (he : ∀ᶠ ε in 𝓝[>] (0:ℝ), LaplaceBound (velocityLaw (u ε)) B) :
    LaplaceBound (velocityLaw f) B := by
  intro ξ
  have hi := (thermal_proxy ha ξ).integrable
  refine ⟨h.bounds.thermal_test ha h.density (by fun_prop) hi,?_⟩
  exact le_of_tendsto (h.thermal ha (by fun_prop) hi) (he.mono fun _ hh => (hh ξ).le)

variable [IsProbabilityMeasure μ]

theorem maxwellLaw_laplace (h : LaplaceBound μ τ) (ha : 0 < a) (hb : b.Folded)
    (ht : 0 ≤ t) : LaplaceBound (maxwellLaw b a μ t) (a+τ) := by
  refine (maxwellApproximation h ha hb ht).laplace (add_pos_of_pos_of_nonneg ha h.nonnegative) ?_
  filter_upwards [eventually_good_cut hb] with ε he
  rw [wildDensity_law he.cutoff ha ht]
  haveI := wild_prob (μ := μ) he.cutoff ht
  exact (h.wild he.cutoff ht).smooth ha

end FengWangKac.Boltzmann
