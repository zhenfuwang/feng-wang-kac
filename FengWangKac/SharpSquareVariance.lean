import FengWangKac.SharpSquareGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Separation of an exponential moment from its equilibrium value -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}

def directional (f : Velocity → ℝ) (e : Velocity) := ∫ v, ⟪e,v⟫_ℝ^2 * f v

theorem two_sided (z : ℝ) : 2 + z^2 ≤ exp z + exp (-z) := by
  have hh (w : ℝ) : w^2 ≤ sinh w ^ 2 := by
    rcases le_total 0 w with h|h
    · exact pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) _
    nlinarith only [mul_le_mul_of_nonpos_right (sinh_le_self_iff.mpr h) h,
      sq_nonneg (sinh w - w)]
  have he := cosh_two_mul (z/2)
  rw [show 2 * (z/2) = z by ring,cosh_eq z] at he
  linarith only [he,cosh_sq_sub_sinh_sq (z/2),hh (z/2)]

theorem parameter {σ : ℝ} (h : 2 < σ) :
    ∃ z > (0:ℝ), 2 * exp (z^2) < 2 + z^2 * σ := by
  have hp : 0 < σ := by linarith
  obtain ⟨s,hs,hs'⟩ := exists_between (div_pos (sub_pos.mpr h) hp)
  have h₁ : s < 1 := hs'.trans ((div_lt_one hp).mpr (by linarith))
  refine ⟨√s,sqrt_pos.mpr hs,?_⟩
  rw [sq_sqrt hs.le]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (exp_bound_div_one_sub_of_interval hs.le h₁) zero_le_two) ?_
  rw [← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr h₁)]
  nlinarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ hp).mp hs') hs]

theorem exceeds (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (he : ‖e‖ = 1) (hs : 2 < directional f e) :
    ∃ x, exp (‖x‖^2) < mgf f x := by
  have hp : 0 < directional f e := by linarith
  have hi : Integrable (fun v => ⟪e,v⟫_ℝ ^ 2 * f v) := Integrable.of_integral_ne_zero hp.ne'
  obtain ⟨z,hz,hgap⟩ := parameter hs
  let y := z • e
  have hn : ‖y‖ = z := by rw [show y = z • e from rfl,norm_smul,he,mul_one,Real.norm_of_nonneg hz.le]
  have hh := integral_mono ((hf.integrable.const_mul 2).add (hi.const_mul (z^2)))
    ((gaussian hl hL hf y).1.add (gaussian hl hL hf (-y)).1) (by
      intro v
      simp only [Pi.add_apply,tilt,y,real_inner_smul_left,inner_neg_left]
      linarith only [mul_le_mul_of_nonneg_right (two_sided (z*⟪e,v⟫_ℝ)) (hf.pos v).le])
  simp only [Pi.add_apply] at hh
  rw [integral_add (hf.integrable.const_mul _) (hi.const_mul _),
    integral_add (gaussian hl hL hf y).1 (gaussian hl hL hf (-y)).1,
    integral_const_mul,integral_const_mul,hf.mass,mul_one] at hh
  have hb : 2 * exp (z^2) < mgf f y + mgf f (-y) := hgap.trans_le hh
  by_cases h : exp (z^2) < mgf f y
  · exact ⟨y,by rwa [hn]⟩
  exact ⟨-y,by rw [norm_neg,hn]; linarith only [hb,h]⟩

theorem maxwellian_identity (x : Velocity) :
    mgf maxwellian ((2:ℝ) • x) = exp (‖x‖^2)^2 := by
  have he (v) : tilt ((2:ℝ) • x) maxwellian v =
      exp (‖x‖^2)^2 * maxwellian (v - (2:ℝ) • x) := by
    rw [tilt,maxwellian,maxwellian,mul_left_comm,← exp_add,
      mul_left_comm (exp _ ^ 2),sq (exp (‖x‖^2)),← exp_add,← exp_add,norm_sub_sq_real,norm_smul,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm v x,Real.norm_of_nonneg zero_le_two]
    ring_nf
  simp_rw [mgf,he]
  rw [integral_const_mul,integral_sub_right_eq_self,integral_maxwellian,mul_one]

end FengWangKac.Sharp.Square
