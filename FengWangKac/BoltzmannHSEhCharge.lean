import FengWangKac.BoltzmannHessianSupport

/-! # Integrability of the pointwise charge of the logarithmic Hessian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Hessian
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized

variable {a s K L R T Λ γ : ℝ} {g : Velocity → ℝ} {b : Angular}
variable {u : ℝ → Velocity → ℝ}
variable {p c C A : ℝ} {f : Velocity → ℝ} {v : Velocity}
variable {ι : Type*} {l : Filter ι} {U : ι → Velocity → ℝ}

theorem curvature_le (hf : LogControl f L) (v : Velocity) :
    ‖curvature f v‖ ≤ 2 * L * bracket v ^ 2 := by
  have hv := bracket_ge_one v
  have hc : Continuous linearEnergy := continuous_const.add (continuous_id.norm.pow 2)
  have he : energyBall (2 * bracket v ^ 2) ∈ 𝓝 v :=
    hc.continuousAt.eventually (ge_mem_nhds (show linearEnergy v < 2 * bracket v ^ 2 by
      rw [bracket_sq]; exact lt_two_mul_self (linearEnergy_pos v)))
  have hl : 0 ≤ L := hf.nonneg
  have hd : LipschitzOnWith ⟨L * (2 * bracket v ^ 2), by positivity⟩
      (fderiv ℝ (logDensity f)) (energyBall (2 * bracket v ^ 2)) := by
    refine LipschitzOnWith.of_dist_le_mul fun w hw z hz => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact hf.variation _ (by nlinarith) _ hw _ hz
  rw [curvature,norm_neg (fderiv ℝ (fderiv ℝ (logDensity f)) v),show 2 * L * bracket v ^ 2 = L * (2 * bracket v ^ 2) by ring]
  exact norm_fderiv_le_of_lipschitzOn ℝ he hd

theorem charge_nonneg (hf : PositiveDensity f) (hp : 0 ≤ p) (v : Velocity) :
    0 ≤ charge p f v := mul_nonneg (hf.pos _).le (phi_nonneg hp _)

theorem charge_measurable (hf : LogSlice f c C a A L) (hp : 0 ≤ p) :
    Measurable (charge p f) :=
  hf.continuous.measurable.mul ((phi_continuous hp).measurable.comp
    (measurable_fderiv ℝ (fderiv ℝ (logDensity f))).neg)

theorem charge_bound (hf : LogSlice f c C a A L) (hp : p ∈ Icc (0:ℝ) 2) (v : Velocity) :
    ‖charge p f v‖ ≤ (3 * (2*L)^p) * (bracket v ^ 4 * bell C a v) := by
  have hv := bracket_ge_one v
  have hl := hf.logControl.nonneg
  have he : ‖curvature f v‖ ^ p ≤ (2*L)^p * bracket v ^ 4 := by
    refine (Real.rpow_le_rpow (norm_nonneg (curvature f v)) (curvature_le hf.logControl v) hp.1).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),show bracket v ^ 4 = (bracket v^2)^2 by ring,
      ← Real.rpow_two (bracket v^2)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ hv) hp.2) (by positivity)
  rw [Real.norm_of_nonneg (charge_nonneg hf.density hp.1 v),charge]
  refine (mul_le_mul (hf.bounds.upper v)
    ((phi_le hp.1 _).trans (mul_le_mul_of_nonneg_left he (by norm_num)))
    (phi_nonneg hp.1 _) ((hf.density.pos _).le.trans (hf.bounds.upper _))).trans_eq ?_
  ring

theorem charge_int (hf : LogSlice f c C a A L) (hp : p ∈ Icc (0:ℝ) 2) :
    Integrable (charge p f) :=
  ((Continuation.power_bell 2 hf.bounds.decay C).const_mul (3 * (2*L)^p)).mono'
    (charge_measurable hf hp.1).aestronglyMeasurable (ae_of_all _ (charge_bound hf hp))

theorem total_nonneg (hf : PositiveDensity f) (hp : 0 ≤ p) : 0 ≤ total p f :=
  integral_nonneg (charge_nonneg hf hp)

end FengWangKac.Boltzmann.Fisher.Hessian
