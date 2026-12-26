import FengWangKac.WeightedContinuumMap

/-!
# Weighted relative Fisher information from the Coulomb pair form

The probe is the relative score divided by a cubic weight. Completing
a square absorbs the mixed term at the cost of the operator norm
already estimated by the pair form.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Continuum

variable {f : Velocity → ℝ} {D c M : ℝ}

private theorem absorb {r X Y Z A F L U : ℝ} (hr : 1 ≤ r) (hm : 1 ≤ M)
    (hc : 0 < c) (hf : 0 ≤ F)
    (ha : c * X ≤ A) (hy : 0 ≤ c^2 * X + 2*c*Y + Z) (hz : Z ≤ U * r^3)
    (he : let b := c / (16*M*r^3)
          2*b*((A+Y)*F) ≤ L + (8*b^2*r^3*X*F)*M) :
    c^2 * (X / r^3 * F) ≤ 32*M*L + 2*U*F := by
  dsimp only at he
  field_simp at he ⊢
  linarith only [he, mul_le_mul_of_nonneg_right ha (mul_nonneg hc.le hf),
    mul_nonneg hy hf, mul_le_mul_of_nonneg_right hz hf]

theorem Data.weighted_slice (h : Data f (maxwellianScore f) D)
    (hz : Centered f (maxwellianScore f))
    (ha : (∫ v, angularMoment f (maxwellianScore f) v) = 0)
    (hi : Integrable (fun v => bracket v ^ 5 * f v))
    (hM : M = ∫ v, bracket v ^ 5 * f v) (hm : 1 ≤ M) (hc : 0 < c)
    (hx : ∀ x : Velocity, c * ‖x‖ ^ 2 ≤ ∫ v, ‖cross v x‖ ^ 2 * f v)
    {w : Velocity} (hs : Integrable (fun v => landauDissipationDensity f (v,w))) :
    c^2 * (‖maxwellianScore f w‖ ^ 2 / bracket w ^ 3 * f w) ≤
      32*M*sectionLoss f w + 2*‖mixedMap f (maxwellianScore f)‖^2 * f w := by
  let T := mixedMap f (maxwellianScore f)
  let q := maxwellianScore f w
  have hu := h.probe_le hz ha hi hs q (c / (16*M*bracket w^3))
  simp only [q, real_inner_self_eq_norm_sq, ← hM] at hu
  have hy : 0 ≤ c^2 * ‖q‖^2 + 2*c*⟪q,T w⟫_ℝ + ‖T w‖^2 := by
    have h' := sq_nonneg ‖c • q + T w‖
    rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc.le] at h'
    linarith only [h']
  have hz' := (linear_sq T w).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (bracket_ge_one w) (by decide : 2 ≤ 3)) (sq_nonneg _))
  exact absorb (bracket_ge_one w) hm hc (h.pos w).le (hx q) hy hz' hu

theorem Data.weighted_fisher (h : Data f (maxwellianScore f) D)
    (hz : Centered f (maxwellianScore f))
    (ha : (∫ v, angularMoment f (maxwellianScore f) v) = 0)
    (hi : Integrable (fun v => bracket v ^ 5 * f v))
    (hI : Integrable (landauDissipationDensity f))
    (hW : Integrable (fun w => ‖maxwellianScore f w‖ ^ 2 / bracket w ^ 3 * f w))
    (h₀ : PositiveDensity f)
    (hM : M = ∫ v, bracket v ^ 5 * f v) (hm : 1 ≤ M) (hc : 0 < c)
    (hv : ∀ T : Velocity →L[ℝ] Velocity, c * ‖T‖ ^ 2 ≤ ∫ w, ‖T w‖ ^ 2 * f w)
    (hx : ∀ x : Velocity, c * ‖x‖ ^ 2 ≤ ∫ v, ‖cross v x‖ ^ 2 * f v) :
    (∫ w, ‖maxwellianScore f w‖ ^ 2 / bracket w ^ 3 * f w) ≤
      ((64*c^2+32) / c^4) * M^2 * landauEntropyDissipation f := by
  let T := mixedMap f (maxwellianScore f)
  have ht := h.mixed_cost hz ha hi hI hM hm hc hv
  obtain ⟨hl,he⟩ := sectionLoss_int hI
  have hi₁ := hl.const_mul (32*M)
  have hi₂ := h₀.integrable.const_mul (2*‖T‖^2)
  have hu := integral_mono_ae (hW.const_mul (c^2)) (hi₁.add'' hi₂)
  rw [integral_const_mul, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul, he,
    h₀.mass, mul_one] at hu
  rw [Measure.volume_eq_prod] at hI
  specialize hu (hI.prod_left_ae.mono fun _ hs => h.weighted_slice hz ha hi hM hm hc hx hs)
  have hd := landauEntropyDissipation_nonneg (fun v => (h.pos v).le)
  have hm' := le_self_pow₀ hm (by decide : 2 ≠ (0 : ℕ))
  have hu' := mul_le_mul_of_nonneg_left hu (sq_nonneg c)
  unfold T at hu'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hu', ht, mul_le_mul_of_nonneg_right hm' (mul_nonneg (sq_nonneg c) hd)]

end FengWangKac.Continuum
