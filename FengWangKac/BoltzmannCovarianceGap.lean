import FengWangKac.BoltzmannMomentumTest

/-! # Covariance separation forces entropy of order at least one over the particle number -/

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

def momentumGap (μ ν : Measure Velocity) (ξ : Velocity) (n : ℕ) :=
  (fourier μ (scaledFrequency n ξ)^n).re - (fourier ν (scaledFrequency n ξ)^n).re

def covarianceGap (μ ν : Measure Velocity) (ξ : Velocity) :=
  exp (-(secondForm μ ξ)/2) - exp (-(secondForm ν ξ)/2)

theorem momentumGap_limit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : HasEnergy μ) (hj : HasEnergy ν) (hm : (∫ v, v ∂μ) = 0)
    (hn : (∫ v, v ∂ν) = 0) (ξ : Velocity) :
    Tendsto (momentumGap μ ν ξ) atTop (𝓝 (covarianceGap μ ν ξ)) :=
  by
    have h₁ := (Complex.continuous_re.tendsto _).comp (hi.fourier_clt hm ξ)
    have h₂ := (Complex.continuous_re.tendsto _).comp (hj.fourier_clt hn ξ)
    exact h₁.sub h₂

theorem covarianceGap_ne (h : secondForm μ ξ ≠ secondForm ν ξ) : covarianceGap μ ν ξ ≠ 0 := by
  intro he
  have hh := Real.exp_injective (sub_eq_zero.mp he)
  exact h (by linarith only [hh])

theorem momentumGap_bound (hf : PositiveDensity f) (hq : PositiveDensity q)
    (hF : ParticleLaw f C a F) (ξ : Velocity) :
    |momentumGap (velocityLaw f) (velocityLaw q) ξ n| ≤ ∫ V, |F V - tensorDensity q V| := by
  let η := scaledFrequency n ξ
  have hm := (momentumTest_continuous (n := n) η).aestronglyMeasurable (μ := volume)
  have hh := tensorDensity_integrable (N := n) hq.integrable
  rw [momentumGap,← momentumTest_law hf hF,← momentumTest_tensor hq,← Real.norm_eq_abs,
    ← integral_sub (hF.integrable.bdd_mul hm ⟨1,momentumTest_bound η⟩)
      (hh.bdd_mul hm ⟨1,momentumTest_bound η⟩)]
  refine norm_integral_le_of_norm_le (hF.integrable.sub' hh).abs ?_
  filter_upwards with V
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (momentumTest_bound _ _)).trans_eq
    (Real.norm_eq_abs _)

theorem momentumGap_entropy (hn : 0 < n) (hf : PositiveDensity f) (hq : PositiveDensity q)
    (hF : ParticleLaw f C a F) (he : EntropyPair F (tensorDensity q)) (ξ : Velocity) :
    (momentumGap (velocityLaw f) (velocityLaw q) ξ n)^2 / 2 ≤
      n * normalizedEntropy F (tensorDensity q) := by
  have hl := (momentumGap_bound hf hq hF ξ).trans (he.pinsker hn)
  have hp := he.entropy_nonneg
  have hh := (Real.le_sqrt (abs_nonneg _) (by positivity)).mp hl
  rw [sq_abs] at hh
  linarith only [hh]

/-- The same positive constants work for every particle law with the prescribed
total momentum distribution. No convergence speed for the central limit is needed. -/
theorem covariance_lower (hf : PositiveDensity f) (hq : PositiveDensity q)
    (hi : HasEnergy (velocityLaw f)) (hj : HasEnergy (velocityLaw q))
    (hm : (∫ v, v ∂velocityLaw f) = 0) (hm' : (∫ v, v ∂velocityLaw q) = 0)
    (hd : secondForm (velocityLaw f) ξ ≠ secondForm (velocityLaw q) ξ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ {F : Configuration n → ℝ} {C a : ℝ},
      ParticleLaw f C a F → EntropyPair F (tensorDensity q) →
      d ≤ (∫ V, |F V - tensorDensity q V|) ∧
      d^2/2 ≤ n * normalizedEntropy F (tensorDensity q) := by
  haveI := velocityLaw_prob hf
  haveI := velocityLaw_prob hq
  have hp := abs_pos.mpr (covarianceGap_ne hd)
  have ht := (momentumGap_limit hi hj hm hm' ξ).abs
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually (lt_mem_nhds (half_lt_self hp))] with n hn hl
  intro F C a hF he
  refine ⟨hl.le.trans (momentumGap_bound hf hq hF ξ),le_trans ?_
    (momentumGap_entropy hn hf hq hF he ξ)⟩
  rw [← sq_abs (momentumGap _ _ _ _)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (half_pos hp).le hl.le _) two_pos.le

end FengWangKac.Boltzmann
