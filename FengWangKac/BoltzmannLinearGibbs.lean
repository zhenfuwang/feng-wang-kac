import FengWangKac.BoltzmannEmpirical
import FengWangKac.BoltzmannAdditiveEnergy

/-! # Uniform one-particle energy bounds from normalized entropy -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

def energyFactor (C a : ℝ) := (1 + linearMoment C a)/(a/2)

theorem energyFactor_pos (hC : 0 < C) (ha : 0 < a) : 0 < energyFactor C a :=
  div_pos (add_pos_of_pos_of_nonneg one_pos (linearMoment_nonneg hC.le _)) (half_pos ha)

theorem TwoGaussians.integrable_energy (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f)) (k : Fin n) :
    Integrable (fun V => F V * linearEnergy (V k)) := by
  have hi := h.kinetic_integrable hf hF
  refine (hF.integrable_left.add hi).mono'
    (hF.integrable_left.aestronglyMeasurable.mul
      ((h.linear_moment hf).measurable.comp (measurable_pi_apply k)).aestronglyMeasurable) ?_
  filter_upwards [hF.nonneg] with V hv
  rw [Real.norm_of_nonneg (mul_nonneg hv ((h.linear_moment hf).nonneg _)),linearEnergy,
    mul_add,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (single_kinetic V k) hv)

theorem TwoGaussians.marginal_energy (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f)) (he : ExchangeableDensity F) (k : Fin n) :
    marginalMean F k linearEnergy ≤
      energyFactor C a * (normalizedEntropy F (tensorDensity f)+1) := by
  have hx := h.linear_moment hf
  have hi := h.integrable_energy hf hF k
  have hh : Integrable (expWeight f linearEnergy (a/2)) := by
    simpa only [expWeight,mul_comm] using (velocityLaw_integrable hf).mp hx.finite
  have hm : (∫ v, expWeight f linearEnergy (a/2) v) ≤ linearMoment C a := by
    have hm := hx.moment
    rw [PositiveDensity.integral_law] at hm
    simpa only [expWeight,mul_comm] using hm
  have hp : 0 < ∫ v, expWeight f linearEnergy (a/2) v := by
    apply lt_of_lt_of_le (b := ∫ v, f v)
    · rw [hf.mass]; exact one_pos
    exact integral_mono hf.integrable hh (fun v => le_mul_of_one_le_right (hf.pos v).le
      (one_le_exp_iff.mpr (mul_nonneg hx.pos.le (hx.nonneg _))))
  rw [← (sampleMean_marginal he hi).2]
  refine (empirical_gibbs (Fin.pos k) hF hx.pos hh (sum_marginal he hi).1).trans ?_
  rw [energyFactor,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hx.pos.le
  linarith only [log_le_sub_one_of_pos hp,hm,mul_nonneg hx.bound_nonneg hF.entropy_nonneg]

theorem TwoGaussians.marginal_error (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hF : EntropyPair F (tensorDensity f)) (he : ExchangeableDensity F)
    (hD : 0 ≤ D) (hψ : ∀ v, |ψ v| ≤ D * linearEnergy v) (k : Fin n) :
    |marginalMean F k ψ| ≤
      D * energyFactor C a * (normalizedEntropy F (tensorDensity f)+1) := by
  rw [marginalMean,← Real.norm_eq_abs,mul_assoc]
  refine (norm_integral_le_of_norm_le ((h.integrable_energy hf hF k).const_mul D) ?_).trans ?_
  · filter_upwards [hF.nonneg] with V hv
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv,mul_left_comm D]
    exact mul_le_mul_of_nonneg_left (hψ _) hv
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.marginal_energy hf hF he k) hD

end FengWangKac.Boltzmann
