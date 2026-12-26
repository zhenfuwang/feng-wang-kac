import FengWangKac.SharpCrowded

/-!
# Exponential bound at one velocity level

The level penalty pays for the product of the one-particle tail
moments. Its second term makes the resulting bound summable in m.
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {N : ℕ} {c M b D : ℝ}

def levelTilt (b : ℝ) (m : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  exp (3*b * velocityTailEnergy ((m:ℝ)/2) v) * f v

private theorem scale_decay (hb : 0 < b) (m : ℕ) :
    exp (-(3*b) * ((m:ℝ) / 2)^2) ≤ (1 + 4/(3*b)) / (m+1) := by
  rw [neg_mul,exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
  have h : (m:ℝ) ≤ m^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
  have h' := mul_le_mul_of_nonneg_left (add_one_le_exp (3*b*((m:ℝ)/2)^2))
    (by positivity : 0 ≤ 1 + 4/(3*b))
  refine le_trans ?_ h'
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hb.le,sq_nonneg (b*m)]

theorem levelTilt_bound (hb : 0 < b) (hc : 6*b ≤ c)
    (hD : (1 + 4/(3*b)) * M ≤ b * D)
    (e : ExponentialEnergy f c M) (m : ℕ) :
    Integrable (levelTilt b m f) ∧ 0 ≤ (∫ v, levelTilt b m f v) ∧
      (∫ v, levelTilt b m f v) ≤ exp (b * D / (m+1)) := by
  let d := exp (-(3*b) * ((m:ℝ) / 2)^2)
  have hd : 0 ≤ d := (exp_pos _).le
  have h : ∀ᵐ v ∂volume, 0 ≤ levelTilt b m f v ∧
      levelTilt b m f v ≤ f v + d * tiltedDensity c f v := by
    filter_upwards [e.nonneg] with v hv
    rw [levelTilt,tiltedDensity]
    refine ⟨mul_nonneg (exp_pos _).le hv,?_⟩
    rw [velocityTailEnergy]
    split_ifs with hr
    · refine le_add_of_nonneg_of_le hv ?_
      unfold d
      rw [← mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_right _ hv
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr.le 2) hb.le,
        mul_le_mul_of_nonneg_right hc (sq_nonneg (bracket v))]
    · rw [mul_zero,exp_zero,one_mul]
      exact le_add_of_nonneg_right (by positivity)
  have hi := e.density_integrable
  have hu := hi.add (e.integrable.const_mul d)
  have ht : Integrable (levelTilt b m f) := by
    have hm := (measurable_const (a := 3*b)).mul (velocityTailEnergy_measurable ((m:ℝ)/2))
    refine hu.mono' (hm.exp.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [h] with v hv
    rw [Real.norm_of_nonneg hv.1]
    exact hv.2
  refine ⟨ht,integral_nonneg_of_ae (h.mono fun _ hv => hv.1),?_⟩
  refine (integral_mono_ae ht hu (h.mono fun _ hv => hv.2)).trans ?_
  rw [integral_add' hi (e.integrable.const_mul d),integral_const_mul,e.mass,add_comm]
  refine le_trans (add_le_add ?_ le_rfl) (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_left e.bound hd).trans ?_
  refine (mul_le_mul_of_nonneg_right (scale_decay hb m) e.bound_pos.le).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hD (by positivity)

theorem level_integral (hb : 0 < b) (hc : 6*b ≤ c)
    (hD : (1 + 4/(3*b)) * M ≤ b * D)
    (e : ExponentialEnergy f c M) (m N : ℕ) :
    Integrable (fun V : Configuration N => exp (levelCost D b m V) * tensorDensity f V) ∧
    (∫ V : Configuration N, exp (levelCost D b m V) * tensorDensity f V) ≤ exp (-b) ^ m := by
  obtain ⟨hi,hn,ht⟩ := levelTilt_bound hb hc hD e m
  let d := -(b*D*N/(m+1)) - b*m
  have he : (fun V : Configuration N => exp (levelCost D b m V) * tensorDensity f V) =
      (fun V => exp d * tensorDensity (levelTilt b m f) V) := by
    funext V
    rw [levelCost,show ∀ z, z - b * D * N / (m + 1) - b * m = d + z by intro z; unfold d; ring,
      exp_add,mul_assoc]
    simp only [velocityTailSum,mul_sum,exp_sum,tensorDensity,levelTilt,prod_mul_distrib]
  rw [he,integral_const_mul,integral_tensorDensity]
  refine ⟨(tensorDensity_integrable hi).const_mul _,?_⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn ht N) (exp_pos d).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_add,← exp_nat_mul]
  congr 1
  unfold d
  ring

end FengWangKac.Sharp
