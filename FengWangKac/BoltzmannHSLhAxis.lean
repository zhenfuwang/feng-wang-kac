import FengWangKac.BoltzmannHSLhDefs

/-! # Almost everywhere differentiability and control of the diagonal log Hessian -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem axis_cont (hf : LogSlice f c C a A L) (i : Fin 3) : Continuous (axis f i) :=
  ((log_c1 hf.logControl).continuous_fderiv le_rfl).clm_apply continuous_const

theorem axis_le (hf : LogControl f L) (i : Fin 3) (v : Velocity) :
    |axis f i v| ≤ L * bracket v := by
  rw [← Real.norm_eq_abs,axis]
  simpa [norm_basis] using ((fderiv ℝ (logDensity f) v).le_opNorm (basis i)).trans
    (mul_le_mul_of_nonneg_right (hf.first v) (norm_nonneg _))

theorem axis_lip (hf : LogControl f L) (i : Fin 3) (hR : 1 ≤ R) :
    LipschitzOnWith ⟨L*R,mul_nonneg hf.nonneg (zero_le_one.trans hR)⟩
      (axis f i) (energyBall R) := by
  refine LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_
  rw [dist_eq_norm,dist_eq_norm,axis,axis,← ContinuousLinearMap.sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_basis,mul_one]
  exact hf.variation R hR v hv w hw

theorem axis_diff (hf : LogControl f L) (i : Fin 3) :
    ∀ᵐ v ∂volume, DifferentiableAt ℝ (axis f i) v := by
  have hc : Continuous linearEnergy := continuous_const.add (continuous_id.norm.pow 2)
  have he (n : ℕ) : ∀ᵐ v ∂volume, v ∈ energyBall (n+1) →
      DifferentiableWithinAt ℝ (axis f i) (energyBall (n+1)) v :=
    (axis_lip hf i (show 1 ≤ (n:ℝ)+1 by simp)).ae_differentiableWithinAt_of_mem
  filter_upwards [ae_all_iff.mpr he] with v hv
  obtain ⟨n,hn⟩ := exists_nat_gt (linearEnergy v)
  have hl : linearEnergy v < (n:ℝ)+1 := by linarith
  exact (hv n hl.le).differentiableAt (hc.continuousAt.eventually
    (ge_mem_nhds hl))

theorem clip_le (hf : LogControl f L) (i : Fin 3) (v : Velocity) :
    clip f i v ≤ 2*L * bracket v ^ 2 := by
  have hp := bracket_ge_one v
  have hl := hf.nonneg
  have hc : Continuous linearEnergy := continuous_const.add (continuous_id.norm.pow 2)
  have hv : energyBall (2 * bracket v ^ 2) ∈ 𝓝 v :=
    hc.continuousAt.eventually (ge_mem_nhds (show linearEnergy v < 2 * bracket v ^ 2 by
      rw [bracket_sq]; exact lt_two_mul_self (linearEnergy_pos v)))
  have hs := norm_fderiv_le_of_lipschitzOn ℝ hv
    (axis_lip hf i (show 1 ≤ 2 * bracket v ^ 2 by nlinarith))
  rw [clip,max_le_iff]
  refine ⟨(neg_le_abs _).trans ?_,by positivity⟩
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_basis,mul_one,show 2*L * bracket v ^ 2 = L*(2*bracket v^2) by ring]
  exact hs

theorem price_meas (hf : LogSlice f c C a A L) (p : ℝ) (i : Fin 3) :
    Measurable (price f p i) :=
  hf.continuous.measurable.mul
    (((((show Measurable (fun v => fderiv ℝ (axis f i) v (basis i)) from
      (show Continuous (fun G : Velocity →L[ℝ] ℝ => G (basis i)) by fun_prop).measurable.comp
        (measurable_fderiv ℝ _))).neg.max
      measurable_const).pow_const p))

theorem price_nonneg (hf : PositiveDensity f) (p : ℝ) (i : Fin 3) (v : Velocity) :
    0 ≤ price f p i v :=
  mul_nonneg (hf.pos _).le (Real.rpow_nonneg (le_max_right _ _) _)

theorem price_int (hf : LogSlice f c C a A L) (hp : p ∈ Icc (0:ℝ) 2) (i : Fin 3) :
    Integrable (price f p i) := by
  refine ((moment_int hf.density hf.bounds (by decide : 0 < 4)).const_mul ((2*L)^p)).mono'
    (price_meas hf p i).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have hl := hf.logControl.nonneg
  have hv := bracket_ge_one v
  rw [Real.norm_of_nonneg (price_nonneg hf.density p i v),price]
  have he : clip f i v ^ p ≤ (2*L)^p * bracket v ^ 4 := by
    refine (Real.rpow_le_rpow (le_max_right _ _) (clip_le hf.logControl i v) hp.1).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),show bracket v ^ 4 = (bracket v^2)^2 by ring,
      ← Real.rpow_two (bracket v^2)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ hv) hp.2) (by positivity)
  exact (mul_le_mul_of_nonneg_left he (hf.density.pos v).le).trans_eq (by ring)

end Fisher.Clipped
end FengWangKac.Boltzmann
