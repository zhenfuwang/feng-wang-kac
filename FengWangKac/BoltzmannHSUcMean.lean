import FengWangKac.BoltzmannHSUcDifferences

/-! # Directional mean-value identities for the mixed quotients -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

theorem displacement (hξ : ‖ξ‖ ≤ 1) (hp : 0 ≤ p) : ‖p • ξ‖ ≤ p := by
  rw [norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_right hp hξ

theorem diff_mean (hf : ContDiff ℝ 1 f) (ξ : Velocity) (hp : 0 < p) (v : Velocity) :
    ∃ t ∈ Ioo (0:ℝ) p, diff ξ p f v = fderiv ℝ f (v + t • ξ) ξ := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => v + s • ξ) ξ t := by
    simpa using ((hasDerivAt_id' t).smul_const ξ).const_add v
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (v + s • ξ))
    (fun s : ℝ => fderiv ℝ f (v + s • ξ) ξ) hp
    (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    (fun s _ => (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (hd s))
  exact ⟨t,ht,by simpa only [zero_smul,add_zero,sub_zero,diff] using he.symm⟩

theorem diff_derivative (hf : ContDiff ℝ 1 f) (ξ η : Velocity) (p : ℝ) (v : Velocity) :
    fderiv ℝ (diff ξ p f) v η = diff ξ p (fun y => fderiv ℝ f y η) v := by
  have hd : Differentiable ℝ (inc (p • ξ) f) :=
    ((hf.differentiable le_rfl).comp (differentiable_id.add_const _)).sub
      (hf.differentiable le_rfl)
  have he : diff ξ p f = (p⁻¹ : ℝ) • inc (p • ξ) f := by
    funext y
    simp only [diff,inc,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [he,((hd v).hasFDerivAt.const_smul p⁻¹).fderiv,inc_derivative _ (hf.differentiable le_rfl),
    ContinuousLinearMap.smul_apply,smul_eq_mul,diff,div_eq_inv_mul]
  rfl

theorem component_derivative (hf : ContDiff ℝ 2 f) (ξ η v : Velocity) :
    fderiv ℝ (fun y => fderiv ℝ f y η) v ξ = fderiv ℝ (fderiv ℝ f) v ξ η := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hc.differentiable le_rfl v) (differentiableAt_const η)]
  simp

theorem mixed_mean (hf : ContDiff ℝ 2 f) (ξ η : Velocity) (hp : 0 < p)
    (hq : 0 < q) (v : Velocity) :
    ∃ t ∈ Ioo (0:ℝ) p, ∃ s ∈ Ioo (0:ℝ) q,
      mixed ξ η p q f v = fderiv ℝ (fderiv ℝ f) (v + s • η + t • ξ) ξ η := by
  have hc : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have he : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨s,hs,hd⟩ := diff_mean (diff_c1 hc ξ p) η hq v
  obtain ⟨t,ht,hh⟩ := diff_mean (he.clm_apply (contDiff_const (c := η))) ξ hp (v+s • η)
  refine ⟨t,ht,s,hs,?_⟩
  rw [mixed_swap,mixed,hd,diff_derivative hc,hh,component_derivative hf]

theorem unit_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Velocity →L[ℝ] F) (hξ : ‖ξ‖ ≤ 1) : ‖a ξ‖ ≤ ‖a‖ :=
  (a.le_opNorm ξ).trans (mul_le_of_le_one_right (norm_nonneg _) hξ)

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
