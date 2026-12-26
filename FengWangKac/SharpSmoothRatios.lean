import FengWangKac.SharpSmoothRatio
import FengWangKac.SharpSmoothMoment

/-!
# Quadratic smoothing error in every finite weighted norm

The two perturbed ratios are measured against their own denominator
densities. All constants are chosen before the smoothing scale and
the density, for any fixed finite exponent.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {h G H l L p : ℝ}

theorem ratio_majorant_le (hG : 0 ≤ G) (hH : 0 ≤ H) (hh' : h ≤ 1) (v : Velocity) :
    ratioMajorant G H h v ≤ (4 * (H+G^2) * h ^ 2) * exp ((2+4*G) * bracket v) := by
  have hx := bracket_pos v
  have h₁ := pow_le_pow_left₀ hx.le (show bracket v ≤ exp (bracket v) by
    linarith only [add_one_le_exp (bracket v)]) 2
  rw [← Real.exp_nat_mul,Nat.cast_ofNat] at h₁
  have h₂ : 4 * G * h * bracket v ≤ 4 * G * bracket v :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hh') hx.le
  rw [add_mul,exp_add]
  unfold ratioMajorant
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * (H+G^2) by positivity))
    (exp_le_exp.mpr h₂) (exp_pos _).le (by positivity)) (sq_nonneg h)).trans_eq ?_
  ring

theorem smooth_ratios (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Velocity → ℝ}, GaussianProfile l L f →
      Differentiable ℝ f → FluxBounds f G H → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      Integrable (fun v => |smooth h f v / f v - 1| ^ p * f v) ∧
      Integrable (fun v => |f v / smooth h f v - 1| ^ p * smooth h f v) ∧
      weightedNorm f (fun v => smooth h f v / f v - 1) p +
        weightedNorm (smooth h f) (fun v => f v / smooth h f v - 1) p ≤ C * h^2 := by
  let A := 4 * (H + G^2)
  let B := 2 + 4 * G
  let l' := l * exp (-2*L) / 2
  let L' := 2*L * exp l
  let M := A * (momentBound l L B p ^ p⁻¹ + momentBound l' L' B p ^ p⁻¹)
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro f hf hd hb h hh hh'
  have hH := hb.hessian_nonneg
  have hA : 0 ≤ A * h ^ 2 := by unfold A; positivity
  have hp' := zero_lt_one.trans_le hp
  have hx := ratio_pointwise hd hf.pos hb hh hh'
  have he := ratio_majorant_le hb.gradient_nonneg hH hh'
  have hs := (smooth_contDiff hd.continuous hh).continuous
  have hr := smooth_profile hl hL hf hd.continuous hh hh'
  obtain ⟨hi,h₁⟩ := exp_norm (B := B) hl hL hA hp' hf
    ((hs.measurable.div hd.continuous.measurable).sub (show Measurable (fun _ : Velocity => (1 : ℝ)) from measurable_const))
    (fun v => (hx v).1.trans (he v))
  obtain ⟨hj,h₂⟩ := exp_norm (B := B) (show 0 < l' by unfold l'; positivity)
    (show 0 < L' by unfold L'; positivity) hA hp' hr
    ((hd.continuous.measurable.div hs.measurable).sub (show Measurable (fun _ : Velocity => (1 : ℝ)) from measurable_const))
    (fun v => (hx v).2.trans (he v))
  refine ⟨hi,hj,(add_le_add h₁ h₂).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 M) (sq_nonneg h))
  unfold M
  exact le_of_eq (by ring)

end FengWangKac.Sharp
