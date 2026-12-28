import FengWangKac.BoltzmannFisherSmoothing

/-! # Preservation of local Lipschitz estimates for the score under logarithmic smoothing -/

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

theorem smoothed_variation (hc : LogControl f L) (hr : r ∈ Ioc (0:ℝ) 1)
    (hR : 1 ≤ R) (hv : v ∈ energyBall R) (hw : w ∈ energyBall R) :
    ‖fderiv ℝ (smooth r (logDensity f)) v - fderiv ℝ (smooth r (logDensity f)) w‖ ≤
      4*L*R * ‖v-w‖ := by
  have hd := log_c1 hc
  have hl := hc.nonneg
  have hR₀ := zero_le_one.trans hR
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro p
  rw [ContinuousLinearMap.sub_apply,smooth_derivative hd hr.1,smooth_derivative hd hr.1]
  refine smooth_difference ((hd.continuous_fderiv le_rfl).clm_apply continuous_const)
    r v w (fun y hy => ?_)
  rw [← ContinuousLinearMap.sub_apply]
  have he := hc.variation (4*R) (by linarith only [hR]) _
    (velocity_shift hr hy hv) _ (velocity_shift hr hy hw)
  rw [sub_sub_sub_cancel_right,show L*(4*R)=4*L*R by ring] at he
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

def raw (r : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  exp (smooth r (logDensity f) v)

def mass (r : ℝ) (f : Velocity → ℝ) := ∫ v, raw r f v

def normalized (r : ℝ) (f : Velocity → ℝ) (v : Velocity) := raw r f v / mass r f

theorem normalized_control (hc : LogControl f L) (hr : r ∈ Ioc (0:ℝ) 1)
    (hm : 0 < mass r f) : LogControl (normalized r f) (4*L) := by
  have hd := (smooth_contDiff hc.diff.continuous hr.1).differentiable (by simp)
  have he : logDensity (normalized r f) = fun v => smooth r (logDensity f) v - log (mass r f) := by
    ext v
    rw [logDensity,normalized,raw,Real.log_div (exp_pos _).ne' hm.ne',log_exp]
  have hh : fderiv ℝ (logDensity (normalized r f)) = fderiv ℝ (smooth r (logDensity f)) := by
    rw [he]
    exact funext fun v => ((hd v).hasFDerivAt.sub_const _).fderiv
  refine ⟨mul_nonneg (by norm_num) hc.nonneg,by rw [he]; exact hd.sub_const _,?_,?_⟩
  · rw [hh]
    exact smoothed_first hc hr
  · rw [hh]
    exact fun _ hR _ hv _ hw => smoothed_variation hc hr hR hv hw

end Approximation
end Fisher

end FengWangKac.Boltzmann
