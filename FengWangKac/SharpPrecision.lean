import FengWangKac.SharpOptimalLocal

/-! # Using the inverse covariance in the Gaussian hypotheses -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp

open Lower
variable {A : Velocity →L[ℝ] Velocity} {u : ℝ → Velocity → ℝ} {T : ℝ}

namespace Lower

theorem Anisotropic.of_precision {P : Velocity →L[ℝ] Velocity} {f : Velocity → ℝ}
    (hs : Lower.Symmetric P) (hp : ∀ v, v ≠ 0 → 0 < quad P v)
    (hn : NonScalar P) {Z : ℝ} (hZ : 0 < Z)
    (hf : ∀ v, f v = exp (-quad P v / 2) / Z)
    (hm : (∫ v, f v) = 1) (he : (∫ v, ‖v‖^2 * f v) = 3) :
    Anisotropic ((-1/2:ℝ) • P) f := by
  have hq (v) : quad ((-1/2:ℝ) • P) v = -quad P v / 2 := by
    simp only [quad,ContinuousLinearMap.smul_apply,real_inner_smul_left]
    ring
  refine ⟨?_,fun v hv => ?_,?_,⟨-log Z,fun v => ?_⟩,hm,he⟩
  · intro v w
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,real_inner_smul_left,
      real_inner_smul_right,hs]
  · rw [hq]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hp v hv)) (by norm_num)
  · rintro ⟨c,hc⟩
    apply hn
    refine ⟨-2*c,fun v => ?_⟩
    have hh := congrArg (fun w : Velocity => (-2:ℝ) • w) (hc v)
    simp only [ContinuousLinearMap.smul_apply,smul_smul] at hh
    norm_num at hh
    simpa only [neg_mul,neg_smul] using hh
  · rw [hf,hq,exp_add,exp_neg,exp_log hZ,div_eq_mul_inv (exp _) Z]

end Lower
end FengWangKac.Sharp
