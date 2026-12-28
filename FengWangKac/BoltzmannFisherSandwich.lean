import FengWangKac.BoltzmannFisherVariation
import FengWangKac.BoltzmannThermal

/-! # Two-sided Gaussian estimates for the smoothed densities and convergence of their masses -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher
namespace Approximation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}

theorem raw_bounds (hf : LogSlice f c C a A L) (hr : r ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    raw r f v ∈ Icc (bell (c*exp (-2*A)) (2*A) v) (bell (C*exp a) (a/2) v) := by
  have hc := hf.bounds.lower_pos
  have hC := hf.bounds.upper_pos
  have h := hf.bounds.exponent
  have ha := hf.bounds.decay
  have hl : 0 < bell (c*exp (-2*A)) (2*A) v := by unfold bell; positivity
  have hu : 0 < bell (C*exp a) (a/2) v := by unfold bell; positivity
  rw [mem_Icc,raw,← Real.log_le_iff_le_exp hl,← Real.le_log_iff_exp_le hu]
  refine smooth_bounds hf.logControl.diff.continuous r v ?_
  intro y hy
  have hs : ‖r • y‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _)
    (by rw [norm_smul,Real.norm_of_nonneg hr.1.le]; exact mul_le_one₀ hr.2 (norm_nonneg _) hy)
  obtain ⟨h₁,h₂⟩ := shift_bounds v (r • y)
  refine ⟨Real.log_le_log hl (le_trans ?_ (hf.bounds.lower _)),
    Real.log_le_log (hf.density.pos _) ((hf.bounds.upper _).trans ?_)⟩
  · rw [bell,bell,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hs h.le,mul_le_mul_of_nonneg_left h₂ h.le])) hc.le
  · rw [bell,bell,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hs ha.le,mul_le_mul_of_nonneg_left h₁ ha.le])) hC.le

theorem raw_smooth (hf : LogSlice f c C a A L) (hr : 0 < r) :
    ContDiff ℝ 2 (raw r f) :=
  ((smooth_contDiff hf.logControl.diff.continuous hr).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).exp

theorem raw_limit (hf : LogSlice f c C a A L) (v : Velocity) :
    Tendsto (fun n => raw (stepSize 1 n) f v) atTop (𝓝 (f v)) := by
  have hc := hf.logControl.diff.continuous
  have he : Tendsto (fun n => smooth (stepSize 1 n) (logDensity f) v)
      atTop (𝓝 (logDensity f v)) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := v)) (ε/2) (half_pos hε)
    filter_upwards [(stepSize_limit 1).eventually (gt_mem_nhds hδ)] with n hn
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (smooth_dist_le hc _ _ _ (ε/2) (fun y hy => ?_)) (half_lt_self hε)
    rw [← dist_eq_norm]
    exact (hd (by rw [dist_eq_norm]; exact (shift_le (stepSize_range zero_lt_one n).1 v y hy).trans_lt hn)).le
  simpa only [raw,logDensity,Real.exp_log (hf.density.pos v)] using he.rexp

theorem mass_limit (hf : LogSlice f c C a A L) :
    Tendsto (fun n => mass (stepSize 1 n) f) atTop (𝓝 1) := by
  rw [show 𝓝 (1:ℝ) = 𝓝 (∫ v, f v) by rw [hf.density.mass]]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (raw_smooth hf (stepSize_range zero_lt_one n).1).continuous.aestronglyMeasurable)
    ((gaussian_integrable_velocity (half_pos hf.bounds.decay)).const_mul (C*exp a))
    (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ (raw_limit hf))
  rw [Real.norm_of_nonneg (show 0 ≤ raw (stepSize 1 n) f v from (exp_pos _).le)]
  exact (raw_bounds hf (stepSize_range zero_lt_one n) v).2

end Approximation
end Fisher

end FengWangKac.Boltzmann
