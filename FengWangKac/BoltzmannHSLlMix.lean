import FengWangKac.BoltzmannHSLlCorollary
import FengWangKac.BoltzmannAppendixMixture

/-! # Admissible thermal mixtures and relative entropy along interpolation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Damping
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


theorem thermal_datum (hT : 0 < T) :
    Datum (thermal T 0) (thermalScale T) (1/(2*T)) (2*(1/(2*T))) := by
  have hp := thermalScale_pos hT
  let d := 1/(2*T)
  have hd : 0 < d := by unfold d; positivity
  have hf : thermal T 0 = bell (thermalScale T) d := by
    funext v
    simp [thermal,d]
  have hl : logDensity (thermal T 0) = fun v => log (thermalScale T) + -d*‖v‖^2 := by
    funext v
    rw [logDensity,hf,bell,log_mul hp.ne' (exp_pos _).ne',log_exp]
  have hder : fderiv ℝ (logDensity (thermal T 0)) =
      fun v => -d • ((2:ℝ) • innerSL ℝ v) := by
    funext v
    rw [hl]
    have hn : HasFDerivAt (fun y : Velocity => ‖y‖^2) ((2:ℝ) • innerSL ℝ v) v := by
      simpa only [two_smul] using (hasStrictFDerivAt_norm_sq v).hasFDerivAt
    exact ((hn.const_mul (-d)).const_add _).fderiv
  have hdn : ‖-d‖ = d := by rw [norm_neg,Real.norm_of_nonneg hd.le]
  refine ⟨thermal_density hT 0,?_,hp,hd,(mul_nonneg zero_le_two hd.le),fun v => by rw [hf],?_,?_⟩
  · rw [hf]
    exact contDiff_const.mul (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  · intro v
    rw [hder,norm_smul,norm_smul,innerSL_apply_norm,hdn,Real.norm_of_nonneg zero_le_two]
    change d * (2 * ‖v‖) ≤ 2*d*bracket v
    linarith only [mul_le_mul_of_nonneg_left (norm_le_bracket v) hd.le]
  intro v
  let J : Velocity →L[ℝ] Velocity →L[ℝ] ℝ := innerSL ℝ
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one
    (fun y => by rw [one_mul]; exact (innerSL_apply_norm ℝ y).le)
  have hh : HasFDerivAt (fun v => -d • ((2:ℝ) • J v)) (-d • ((2:ℝ) • J)) v :=
    (J.hasFDerivAt.const_smul (2:ℝ)).const_smul (-d)
  rw [hder,hh.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    norm_smul,norm_smul,hdn,Real.norm_of_nonneg zero_le_two]
  change d * (2 * ‖J y‖) ≤ 2*d*bracket v^2*‖y‖
  have hx : ‖J y‖ ≤ bracket v^2*‖y‖ := (J.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (hJ.trans (one_le_pow₀ (bracket_ge_one v))) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hx hd.le]

theorem entropy_mix (hf : Datum f C a L) (hg : Datum g K A B) (hδ : δ ∈ Icc 0 1) :
    velocityEntropy (mix δ g f) g ≤ δ * velocityEntropy f g := by
  have hm := hg.mix hf hδ
  have hh := entropy_int hm.density hm.slice.bounds hg.density hg.slice.bounds
  have hi := entropy_int hf.density hf.slice.bounds hg.density hg.slice.bounds
  rw [velocityEntropy,velocityEntropy,← integral_const_mul]
  refine integral_mono hh (hi.const_mul _) ?_
  intro v
  dsimp only
  have hz := Real.convexOn_mul_log.2 (show g v ∈ Ici (0:ℝ) from (hg.density.pos v).le)
    (show f v ∈ Ici (0:ℝ) from (hf.density.pos v).le)
    (sub_nonneg.mpr hδ.2) hδ.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hz
  rw [log_div (hm.density.pos v).ne' (hg.density.pos v).ne',
    log_div (hf.density.pos v).ne' (hg.density.pos v).ne',mix]
  linarith only [hz]

end Continuation.Damping
end FengWangKac.Boltzmann
