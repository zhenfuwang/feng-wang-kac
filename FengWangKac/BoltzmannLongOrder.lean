import FengWangKac.BoltzmannLongComparison
import FengWangKac.RenyiComparison
import Mathlib.Probability.Moments.MGFAnalytic

/-! # The small-order limit of the one-particle Rényi divergence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}

open ProbabilityTheory

def score (f g : Velocity → ℝ) (v : Velocity) := log (f v / g v)

theorem moment_iff (hf : PositiveDensity f) :
    r ∈ integrableExpSet (score f g) (velocityLaw f) ↔ Integrable (renyiIntegrand r f g) := by
  change Integrable (fun v => exp (r * score f g v)) (velocityLaw f) ↔ _
  rw [velocityLaw_integrable hf]
  unfold renyiIntegrand
  simp only [score,mul_comm (exp _) (f _)]

theorem moment_zero (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hr : 0 < r) (hi : Integrable (renyiIntegrand r f g)) :
    0 ∈ interior (integrableExpSet (score f g) (velocityLaw f)) := by
  have h₁ : (-1:ℝ) ∈ integrableExpSet (score f g) (velocityLaw f) := by
    rw [moment_iff hf]
    refine hg.integrable.congr (ae_of_all _ fun v => ?_)
    rw [renyiIntegrand,neg_one_mul,exp_neg,exp_log (div_pos (hf.pos v) (hg.pos v)),
      inv_div,mul_div_cancel₀ _ (hf.pos v).ne']
  have h₂ := (moment_iff hf).mpr hi
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (Icc_mem_nhds neg_one_lt_zero hr) ?_
  exact Icc_subset_segment.trans (convex_integrableExpSet.segment_subset h₁ h₂)

theorem divergence_limit (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hr : 0 < r) (hi : Integrable (renyiIntegrand r f g)) :
    Tendsto (fun t => renyiDivergence t f g) (𝓝[>] (0:ℝ)) (𝓝 (velocityEntropy f g)) := by
  haveI := velocityLaw_prob hf
  have hm := moment_zero hf hg hr hi
  have h := (analyticAt_cgf hm).differentiableAt.hasDerivAt
  rw [deriv_cgf_zero hm,measureReal_univ_eq_one,div_one,velocityLaw_integral hf] at h
  have he : (∫ v, score f g v * f v) = velocityEntropy f g := by
    unfold velocityEntropy score
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [he] at h
  refine (hasDerivAt_iff_tendsto_slope_left_right.mp h).2.congr' ?_
  filter_upwards with t
  rw [slope_def_field,cgf_zero,sub_zero,sub_zero,cgf,mgf,velocityLaw_integral hf,
    renyiDivergence,renyiMoment]
  simp only [renyiIntegrand,score,mul_comm (exp _) (f _)]

end LongTime

end FengWangKac.Boltzmann
