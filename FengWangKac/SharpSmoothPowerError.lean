import FengWangKac.SharpSmoothErrorMoment

/-!
# Tensor exponential moment of the scalar smoothing error

For either sign the one-particle exponential moment is at most
exp(C h²). Tensorization gives the bound in Section 4 as soon as
N h² ≤ 1, independent of the auxiliary exponent.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {l L G H h : ℝ} {N : ℕ}

theorem error_exp_bound (s : ℝ) (hs : |s| ≤ 1) (z : ℝ) :
    exp (s*z) ≤ 1 + s*z + 2 * z^2 * exp |z| := by
  have hx : |s*z| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,sq_abs] at h₂
  exact (error_exp_taylor _).trans (add_le_add le_rfl
    (mul_le_mul (mul_le_mul_of_nonneg_left h₂ zero_le_two)
      (exp_le_exp.mpr hx) (exp_pos _).le (by positivity)))

theorem Slice.error_one (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (s : ℝ) (hs : |s| ≤ 1) :
    Integrable (fun v => exp (s * scalarError h f v) * smooth h f v) ∧
    (∫ v, exp (s * scalarError h f v) * smooth h f v) ≤ exp (errorMomentScale l L G H * h^2) := by
  let ρ := smooth h f
  let e := scalarError h f
  let J := fun v => e v ^ 2 * exp |e v| * ρ v
  let M := fun v => ρ v + s * (ρ v * e v) + 2 * J v
  have hp : ∀ v, 0 < ρ v := (d.averaged hh hh').profile.pos
  have hm : (∫ v, ρ v) = 1 := (d.averaged hh hh').profile.mass
  have hi : Integrable ρ := (d.averaged hh hh').profile.integrable
  obtain ⟨hc,hz⟩ := d.centered hh hh'
  obtain ⟨hj,hb⟩ := d.error_square hh hh'
  have h₁ := hi.add'' (hc.const_mul s)
  have hM : Integrable M := h₁.add'' (hj.const_mul 2)
  have hX : Continuous (fun v => exp (s * e v) * ρ v) :=
    (continuous_const.mul (d.scalar_continuous hh hh')).rexp.mul
      (d.averaged hh hh').diff.continuous
  have hw (v) : exp (s * e v) * ρ v ≤ M v := by
    refine (mul_le_mul_of_nonneg_right (error_exp_bound s hs _) (hp v).le).trans_eq ?_
    unfold M J
    ring
  have hY : Integrable (fun v => exp (s * e v) * ρ v) := by
    refine hM.mono' hX.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hp v).le)]
    exact hw v
  refine ⟨hY,(integral_mono hY hM hw).trans ?_⟩
  unfold M J e ρ
  rw [integral_add h₁ (hj.const_mul 2),integral_add hi (hc.const_mul s),integral_const_mul,
    integral_const_mul,hz,hm,mul_zero,add_zero]
  exact (add_le_add le_rfl hb).trans (by rw [add_comm]; exact add_one_le_exp _)

theorem Slice.power_error_exp (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (hN : (N:ℝ) * h^2 ≤ 1) (s : ℝ) (hs : |s| ≤ 1) :
    Integrable (fun V : Configuration N =>
      exp (s * ∑ i, scalarError h f (V i)) * tensorDensity (smooth h f) V) ∧
    (∫ V : Configuration N, exp (s * ∑ i, scalarError h f (V i)) *
      tensorDensity (smooth h f) V) ≤ exp (errorMomentScale l L G H) := by
  obtain ⟨hi,hb⟩ := d.error_one hh hh' s hs
  have he : (fun V : Configuration N =>
      exp (s * ∑ i, scalarError h f (V i)) * tensorDensity (smooth h f) V) =
      tensorDensity (fun v => exp (s * scalarError h f v) * smooth h f v) := by
    funext V
    simp only [tensorDensity,mul_sum,exp_sum,prod_mul_distrib]
  rw [he,integral_tensorDensity]
  have hz := integral_nonneg (μ := volume) fun v => mul_nonneg (exp_pos (s * scalarError h f v)).le
    ((d.averaged hh hh').profile.pos v).le
  refine ⟨tensorDensity_integrable hi,(pow_le_pow_left₀ hz hb N).trans ?_⟩
  rw [← exp_nat_mul,exp_le_exp,mul_left_comm]
  exact mul_le_of_le_one_right (errorMomentScale_nonneg _ _ _ _ d.upper) hN

theorem Slice.power_error (d : Slice l L G H f) (hh : 0 < h) (hh' : h ≤ 1)
    (hN : (N:ℝ) * h^2 ≤ 1) (s : ℝ) (hs : |s| ≤ 1) :
    Integrable (fun V : Configuration N =>
      exp (s * ∑ i, scalarError h f (V i)) * tensorDensity (smooth h f) V) ∧
    log (∫ V : Configuration N, exp (s * ∑ i, scalarError h f (V i)) *
      tensorDensity (smooth h f) V) ≤ errorMomentScale l L G H := by
  obtain ⟨hi,hb⟩ := d.power_error_exp hh hh' hN s hs
  refine ⟨hi,?_⟩
  have hz := integral_nonneg (μ := volume) fun V : Configuration N =>
    mul_nonneg (exp_pos (s * ∑ i, scalarError h f (V i))).le
      (tensorDensity_pos (d.averaged hh hh').profile.pos V).le
  rcases hz.eq_or_lt with hz | hz
  · rw [← hz,Real.log_zero]
    exact errorMomentScale_nonneg _ _ _ _ d.upper
  exact (Real.log_le_iff_le_exp hz).mpr hb

end FengWangKac.Sharp
