import FengWangKac.ShortTailMarginalPair
import FengWangKac.ShortTailMarginalKernel

/-!
# Singular two-particle moments on the high branch

Marginalization of the energy-weighted density retains the Gaussian
product bound. The spare energy exponential pays for both fourth powers
without changing the exponential rate in the particle number.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

variable {L : ℝ}

theorem weighted_singular_moment (hL : 0 < L) :
    ∃ B > (0:ℝ), ∀ {N : ℕ} {G : Configuration N → ℝ},
      Dominated L G → Integrable G → ∀ i j : Fin N, i ≠ j →
      Integrable (fun V => ‖V i-V j‖⁻¹ ^ 2 * (exp (energyTilt L * energy V) * G V)) ∧
      (∫ V, ‖V i-V j‖⁻¹ ^ 2 * (exp (energyTilt L * energy V) * G V)) ≤
        B * exp (-2 * (N:ℝ)) := by
  let φ (p : Velocity × Velocity) := ‖p.1-p.2‖⁻¹ ^ 2
  let J (p : Velocity × Velocity) := φ p * (reference L p.1 * reference L p.2)
  have hi : Integrable J := reference_inverse_square hL
  have hm : Measurable φ := by unfold φ; fun_prop
  refine ⟨|∫ p, J p|+1,by positivity,?_⟩
  intro N G h hiG i j hij
  obtain ⟨g,hg,hb⟩ := h.marginal_weighted_pair hL hiG i j hij
  have he : ∀ᵐ p ∂volume, φ p * g p ≤ J p * exp (-2 * (N:ℝ)) := by
    filter_upwards [hb] with p hp
    refine (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq ?_
    unfold J φ
    ring
  have hj : Integrable (fun p => φ p * g p) := by
    refine (hi.mul_const (exp (-2 * (N:ℝ)))).mono' (hm.mul hg.measurable).aestronglyMeasurable ?_
    filter_upwards [he,hg.nonneg] with p hp hn
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hn)]
    exact hp
  refine ⟨(hg.integrable_iff φ hm).mpr hj,(hg.integral φ hm).le.trans ?_⟩
  refine (integral_mono_ae hj (hi.mul_const (exp (-2 * (N:ℝ)))) he).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)) (exp_pos _).le

theorem singular_moment (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ {N : ℕ} {G : Configuration N → ℝ},
      Dominated L G → Integrable G → ∀ i j : Fin N, i ≠ j →
      Integrable (fun V => ‖V i-V j‖⁻¹ ^ 2 * (bracket (V i)^4 + bracket (V j)^4) * G V) ∧
      (∫ V, ‖V i-V j‖⁻¹ ^ 2 * (bracket (V i)^4 + bracket (V j)^4) * G V) ≤
        C * exp (-2 * (N:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := weighted_singular_moment hL
  let A := ((4:ℕ) / energyTilt L)^4
  have hA : 0 < A := by have := tilt_pos hL; unfold A; positivity
  refine ⟨(A+A)*B,by positivity,?_⟩
  intro N G h hi i j hij
  obtain ⟨he,hf⟩ := hb h hi i j hij
  let J (V : Configuration N) := ‖V i-V j‖⁻¹ ^ 2 * (exp (energyTilt L * energy V) * G V)
  let φ (V : Configuration N) := ‖V i-V j‖⁻¹ ^ 2 * (bracket (V i)^4 + bracket (V j)^4)
  have hm : Measurable φ := by unfold φ bracket; fun_prop
  have hp : ∀ᵐ V ∂volume, φ V * G V ≤ (A+A) * J V := by
    filter_upwards [h] with V hv
    have hq := add_le_add (bracket_le_exp hL (m := 4) (by decide) V i)
      (bracket_le_exp hL (m := 4) (by decide) V j)
    change _ ≤ A * _ + A * _ at hq
    rw [← add_mul] at hq
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq
      (sq_nonneg (‖V i-V j‖⁻¹))) hv.1).trans_eq ?_
    unfold J
    ring
  have hj : Integrable (fun V => φ V * G V) := by
    refine (he.const_mul (A+A)).mono'
      (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [hp,h] with V hv hn
    have hφ : 0 ≤ φ V := by unfold φ; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hφ hn.1)]
    exact hv
  refine ⟨hj,(integral_mono_ae hj (he.const_mul (A+A)) hp).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

end FengWangKac.ShortTail
