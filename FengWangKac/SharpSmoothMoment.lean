import FengWangKac.SharpSmoothProfile

/-!
# Gaussian moments of linear exponential envelopes

A bound by a linear exponential times the square of the scale in
velocity yields an order-two bound in every finite real moment.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {f g : Velocity → ℝ} {l L h A B p : ℝ}

def weightedNorm (f g : Velocity → ℝ) (p : ℝ) :=
  (∫ v, |g v| ^ p * f v) ^ p⁻¹

def momentBound (l L B p : ℝ) :=
  L * exp (l/2 + (p*B)^2 / (2*l)) * ∫ v : Velocity, exp (-(l/2) * ‖v‖ ^ 2)

theorem momentBound_nonneg (hL : 0 < L) (l B p : ℝ) : 0 ≤ momentBound l L B p :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le)

theorem linear_gaussian (hl : 0 < l) (d : ℝ) (v : Velocity) :
    d * bracket v + -l * ‖v‖ ^ 2 ≤ l/2 + d^2 / (2*l) + -(l/2) * ‖v‖ ^ 2 := by
  have he := sq_nonneg (l * bracket v - d)
  rw [sub_sq,mul_pow,bracket_sq] at he
  field_simp
  linarith only [he]

theorem exp_moment (hl : 0 < l) (hL : 0 < L) (hA : 0 ≤ A) (hp : 0 < p)
    (hf : GaussianProfile l L f) (hg : Measurable g)
    (hb : ∀ v, |g v| ≤ A * exp (B * bracket v)) :
    Integrable (fun v => |g v| ^ p * f v) ∧
    (∫ v, |g v| ^ p * f v) ≤ A ^ p * momentBound l L B p := by
  let K := A ^ p * (L * exp (l/2 + (p*B)^2 / (2*l)))
  let H := fun v : Velocity => K * exp (-(l/2) * ‖v‖ ^ 2)
  have hi : Integrable H := (gaussian_integrable_velocity (half_pos hl)).const_mul K
  have hw : ∀ᵐ v ∂volume, |g v| ^ p * f v ≤ H v := by
    filter_upwards [hf.upper] with v hv
    refine (mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (hb v) hp.le)
      hv (hf.pos _).le (by positivity)).trans ?_
    rw [Real.mul_rpow hA (exp_pos _).le,← Real.exp_mul]
    have he := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (linear_gaussian hl (p*B) v)) (show 0 ≤ A^p * L by positivity)
    rw [show (B * bracket v) * p = p * B * bracket v by ring]
    rw [exp_add,exp_add (l/2 + _)] at he
    unfold H K
    convert he using 1 <;> ring_nf
  have hi' : Integrable (fun v => |g v| ^ p * f v) := by
    have ha : Measurable (fun v => |g v| ^ p) :=
      (continuous_abs.measurable.comp hg).pow_const p
    refine hi.mono' (ha.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_
    filter_upwards [hw] with v hv
    rwa [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf.pos v).le)]
  refine ⟨hi',(integral_mono_ae hi' hi hw).trans_eq ?_⟩
  rw [momentBound]
  unfold H K
  rw [integral_const_mul]
  ring

theorem exp_norm (hl : 0 < l) (hL : 0 < L) (hA : 0 ≤ A) (hp : 0 < p)
    (hf : GaussianProfile l L f) (hg : Measurable g)
    (hb : ∀ v, |g v| ≤ A * exp (B * bracket v)) :
    Integrable (fun v => |g v| ^ p * f v) ∧
    weightedNorm f g p ≤ A * momentBound l L B p ^ p⁻¹ := by
  obtain ⟨hi,he⟩ := exp_moment hl hL hA hp hf hg hb
  refine ⟨hi,(Real.rpow_le_rpow (integral_nonneg fun v =>
    mul_nonneg (by positivity) (hf.pos v).le) he (inv_nonneg.mpr hp.le)).trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) (momentBound_nonneg hL _ _ _),
    ← Real.rpow_mul hA,mul_inv_cancel₀ hp.ne', Real.rpow_one]

end FengWangKac.Sharp
