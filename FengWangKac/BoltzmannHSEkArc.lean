import FengWangKac.BoltzmannHSEkRotation

/-! # Absolute variation around a collision arc -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

theorem fundamental {F P : ℝ → ℝ} (hc : Continuous P)
    (h : ∀ r, ∃ d, HasDerivAt F d r ∧ ‖d‖ ≤ P r) (s : ℝ) :
    |F s - F 0| ≤ ∫ r in uIoc 0 s, P r := by
  have hh (r) : HasDerivAt F (deriv F r) r ∧ ‖deriv F r‖ ≤ P r := by
    obtain ⟨d,hd,hle⟩ := h r
    rw [hd.deriv]
    exact ⟨hd,hle⟩
  have hp : IntegrableOn P (uIoc 0 s) := intervalIntegrable_iff.mp
    (hc.intervalIntegrable 0 s)
  have hi : IntegrableOn (deriv F) (uIoc 0 s) := hp.mono'
    (measurable_deriv F).aestronglyMeasurable (ae_of_all _ fun r => (hh r).2)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (hh r).1)
    (intervalIntegrable_iff.mpr hi), ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (integral_mono hi.norm hp (fun r => (hh r).2))

theorem product_derivative (hf : LogSlice f c C a A L) {v w y : Velocity}
    (hy : ‖y‖ ≤ ‖v-w‖) :
    ‖fderiv ℝ f v y * f w + f v * fderiv ℝ f w (-y)‖ ≤ density f (v-w) w := by
  have h₁ := (fderiv ℝ f v).le_opNorm y
  have h₂ := (fderiv ℝ f w).le_opNorm (-y)
  rw [norm_neg] at h₂
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (hf.density.pos v).le,
    Real.norm_of_nonneg (hf.density.pos w).le,density,sub_add_cancel]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  unfold slope
  linarith only [mul_le_mul_of_nonneg_right h₃ (hf.density.pos w).le,
    mul_le_mul_of_nonneg_left h₄ (hf.density.pos v).le]

theorem arc_derivative (hf : LogSlice f c C a A L) (v : Velocity) (x : Spin) (r : ℝ) :
    ∃ d, HasDerivAt (fun s => f (v + kick s x) * f (partner v x - kick s x)) d r ∧
      ‖d‖ ≤ motion f r (x,v) := by
  have hd := (LongTime.slice_c1 hf).differentiable le_rfl
  have hk := kick_derivative x r
  have hv := (hd (v+kick r x)).hasFDerivAt.comp_hasDerivAt r (hk.const_add v)
  have hw := (hd (partner v x - kick r x)).hasFDerivAt.comp_hasDerivAt r
    (hk.const_sub (partner v x))
  refine ⟨_,hv.mul hw,?_⟩
  have he : v + kick r x - (partner v x - kick r x) = spoke x r := by
    unfold partner kick
    module
  have hy : ‖(2:ℝ)⁻¹ • spoke x (r+π/2)‖ ≤
      ‖v + kick r x - (partner v x - kick r x)‖ := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
      spoke_norm,spoke_norm]
    linarith only [abs_nonneg x.1]
  have hp := product_derivative hf hy
  rw [he] at hp
  exact hp

theorem change_le (hf : LogSlice f c C a A L) (v : Velocity) (x : Spin) (s : ℝ) :
    |Decay.spinChange f v s x| ≤ ∫ r in uIoc 0 s, motion f r (x,v) := by
  have hmx : Continuous (fun r : ℝ => (r,x,v)) := continuous_id.prodMk continuous_const
  have hc := (motion_continuous hf).comp hmx
  have h := fundamental (P := fun r => motion f r (x,v)) hc (arc_derivative hf v x) s
  simpa only [Decay.spinChange,show kick 0 x = 0 by simp [kick],add_zero,sub_zero] using h

end Fisher.Temporal
end FengWangKac.Boltzmann
