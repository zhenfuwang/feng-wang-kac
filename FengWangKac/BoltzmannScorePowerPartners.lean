import FengWangKac.BoltzmannScorePowerWindow

/-! # The two partner errors cost at most nine times the Fisher information -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

def error (f : Velocity → ℝ) (x : Velocity) (s : ℝ) (J : Spin) :=
  FisherAt f (partner x J) + FisherAt f (partner x J - kick s J)

theorem error_nn (hf : PositiveDensity f) (x : Velocity) (s : ℝ) (J : Spin) :
    0 ≤ error f x s J := add_nonneg (fisherAt_pos hf _) (fisherAt_pos hf _)

theorem error_expected (hf : LogSlice f c C a A L) (x : Velocity) (hs : FoldAngle s) :
    Expected (spinLaw 0) (error f x s) (9*Fisher.information f) := by
  have hi : Expected volume (FisherAt f) (Fisher.information f) :=
    ⟨fisherAt_int hf,(fisherAt_integral hf).le⟩
  have hp := Raw.partner_value hi (fisherAt_meas hf) x
  have hq := Raw.transfer hs.half_pos hi (fisherAt_meas hf) x (s/2)
  have he : (cos (s/2)^3)⁻¹ ≤ 8 :=
    (inv_le_iff_one_le_mul₀ (pow_pos hs.half_pos 3)).mpr (by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hs.half_lower 3])
  have h := hp.add hq
  unfold error
  simp_rw [partner_half]
  exact h.trans (by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ Fisher.information f by
      rw [← fisherAt_integral hf]; exact integral_nonneg (fisherAt_pos hf.density))])

theorem error_total (hf : LogSlice f c C a A L) (x : Velocity)
    (hr : 0 < r) (hr' : r ≤ π/2) :
    Expected (window r) (Function.uncurry (error f x)) (r*(9*Fisher.information f)) := by
  have hc : Continuous (fun p : ℝ × Spin => partner x p.2) := by fun_prop
  have hc' : Continuous (fun p : ℝ × Spin => partner x p.2-kick p.1 p.2) := by fun_prop
  have hm := ((fisherAt_meas hf).comp hc.measurable).add ((fisherAt_meas hf).comp hc'.measurable)
  simp only [Function.comp_def] at hm
  have hi : Expected (volume.restrict (Ioc 0 r)) (fun _ => 9*Fisher.information f)
      (r*(9*Fisher.information f)) := by
    refine ⟨integrableOn_const measure_Ioc_lt_top.ne,?_⟩
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hr.le,sub_zero,smul_eq_mul]
  exact Temporal.joint hm (fun _ => error_nn hf.density _ _ _) hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      error_expected hf x ⟨hs.1,hs.2.trans hr'⟩)

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
