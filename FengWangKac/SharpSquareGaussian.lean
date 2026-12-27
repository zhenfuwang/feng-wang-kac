import FengWangKac.SharpSquareMoment
import FengWangKac.FluxEnvelope
import FengWangKac.RenyiEquilibrium

/-! # Uniform exponential moments and their continuity in the density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}

def bound (l L : ℝ) (x : Velocity) :=
  L * exp (‖x‖^2/(2*l)) * ∫ v : Velocity, exp (-(l/2)*‖v‖^2)

theorem gaussian (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f) (x : Velocity) :
    Integrable (tilt x f) ∧ mgf f x ≤ bound l L x := by
  have hb (v : Velocity) : ⟪x,v⟫_ℝ + -l * ‖v‖ ^ 2 ≤ ‖x‖^2/(2*l) + -(l/2)*‖v‖^2 := by
    have hh := (le_abs_self _).trans (abs_real_inner_le_norm x v)
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hh hl.le,sq_nonneg (‖x‖-l*‖v‖)]
  let C := L * exp (‖x‖^2/(2*l))
  have hi := (gaussian_integrable_velocity (half_pos hl)).const_mul C
  have hm : Continuous (fun v => exp ⟪x,v⟫_ℝ) := by fun_prop
  have hu : ∀ᵐ v ∂volume, tilt x f v ≤ C * exp (-(l/2)*‖v‖^2) := by
    filter_upwards [hf.upper] with v hv
    refine (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans ?_
    unfold C
    rw [mul_left_comm,← exp_add,mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hb v)) hL.le
  have ht : Integrable (tilt x f) := by
    refine hi.mono' (hm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
    filter_upwards [hu] with v hv
    rw [tilt,Real.norm_of_nonneg (mul_pos (exp_pos _) (hf.pos v)).le]
    exact hv
  exact ⟨ht,(integral_mono_ae ht hi hu).trans_eq (integral_const_mul _ _)⟩

theorem continuity (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hg : GaussianProfile l L g) (x : Velocity) :
    (mgf f x - mgf g x)^2 ≤ velocityL1 f g * (2 * bound l L ((2:ℝ) • x)) := by
  obtain ⟨hi,_⟩ := gaussian hl hL hf x
  obtain ⟨hj,_⟩ := gaussian hl hL hg x
  obtain ⟨hi',hi''⟩ := gaussian hl hL hf ((2:ℝ) • x)
  obtain ⟨hj',hj''⟩ := gaussian hl hL hg ((2:ℝ) • x)
  have hc := KacRoundError.integral_cauchy (hf.integrable.sub hg.integrable).abs (hi.sub hj)
    (hi'.add hj') (by
      filter_upwards with v
      have hp := hf.pos v
      have hq := hg.pos v
      simp only [Pi.sub_apply,Pi.add_apply,tilt,real_inner_smul_left,two_mul,exp_add]
      refine ⟨abs_nonneg _,by positivity,?_⟩
      rw [← mul_sub,mul_pow,← sq_abs (f v - g v),sq |f v - g v|,← mul_add]
      have he : |f v - g v| ≤ f v + g v := abs_le.mpr ⟨by linarith,by linarith⟩
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg (f v - g v)))
        (sq_nonneg (exp ⟪x,v⟫_ℝ))).trans_eq (by ring))
  simp only [Pi.sub_apply,Pi.add_apply] at hc
  rw [integral_sub hi hj,integral_add hi' hj'] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left ((add_le_add hi'' hj'').trans_eq (two_mul _).symm)
    (velocityL1_nonneg _ _))

end FengWangKac.Sharp.Square
