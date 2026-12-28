import FengWangKac.BoltzmannLongOrder

/-! # Quadratic remainder for the logarithm of the likelihood moment -/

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

theorem analytic_error {G : ℝ → ℝ} (h : AnalyticAt ℝ G 0) (h₀ : G 0 = 0) :
    ∃ K, 0 < K ∧ ∀ᶠ t in 𝓝 (0:ℝ), |G t - deriv G 0 * t| ≤ K*t^2 := by
  obtain ⟨K,hK,hb⟩ := h.deriv.differentiableAt.isBigO_sub.exists_pos
  have hs : ∀ᶠ x in 𝓝 (0:ℝ), AnalyticAt ℝ G x ∧
      ‖deriv G x - deriv G 0‖ ≤ K * ‖x-0‖ := h.eventually_analyticAt.and hb.bound
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨K,hK,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with t ht
  let S := Metric.closedBall (0:ℝ) (dist t 0)
  have hf (r) (hr : r ∈ S) := he ((Metric.mem_closedBall.mp hr).trans_lt (Metric.mem_ball.mp ht))
  have hd (r) (hr : r ∈ S) :
      HasDerivWithinAt (fun x => G x - deriv G 0 * x) (deriv G r - deriv G 0) S r := by
    simpa only [mul_one] using ((hf r hr).1.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' r).const_mul (deriv G 0))).hasDerivWithinAt
  have hu (r) (hr : r ∈ S) : ‖deriv G r - deriv G 0‖ ≤ K * dist t 0 := by
    refine (hf r hr).2.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp hr
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hu
    (convex_closedBall _ _) (Metric.mem_closedBall_self dist_nonneg)
    (Metric.mem_closedBall.mpr le_rfl)
  simpa only [h₀,mul_zero,sub_zero,Real.dist_eq,Real.norm_eq_abs,mul_assoc,
    ← sq,sq_abs] using hh

theorem quadratic_moment (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hr : 0 < r) (hi : Integrable (renyiIntegrand r f g)) :
    ∃ K, 0 < K ∧ ∀ᶠ t in 𝓝 (0:ℝ), Integrable (renyiIntegrand t f g) ∧
      0 < renyiMoment t f g ∧
      |log (renyiMoment t f g) - velocityEntropy f g * t| ≤ K*t^2 := by
  haveI := velocityLaw_prob hf
  have hm := moment_zero hf hg hr hi
  obtain ⟨K,hK,hb⟩ := analytic_error (analyticAt_cgf hm) cgf_zero
  have he (t : ℝ) : mgf (score f g) (velocityLaw f) t = renyiMoment t f g := by
    rw [mgf,velocityLaw_integral hf,renyiMoment]
    simp only [renyiIntegrand,score,mul_comm (exp _) (f _)]
  have hu : deriv (cgf (score f g) (velocityLaw f)) 0 = velocityEntropy f g := by
    rw [deriv_cgf_zero hm,measureReal_univ_eq_one,div_one,velocityLaw_integral hf]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,mem_interior_iff_mem_nhds.mp hm] with t ht h'
  have hp := mgf_pos' (NeZero.ne (velocityLaw f)) (integrable_of_mem_integrableExpSet h')
  rw [he] at hp
  rw [hu,cgf,he] at ht
  exact ⟨(moment_iff hf).mp h',hp,ht⟩

end LongTime

end FengWangKac.Boltzmann
