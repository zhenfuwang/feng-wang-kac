import FengWangKac.WeightedContinuumProbe

/-!
# A one-velocity inequality with the Coulomb denominator

The probe is arbitrary at the second velocity. Completing the square
against the true entropy production leaves a fifth moment of the first
velocity and a cubic weight on the second.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Continuum

variable {f : Velocity → ℝ} {D : ℝ}

private theorem completion {r a b d : ℝ} (X Y : Velocity) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (he : ‖X‖ ^ 2 * a = r * d) :
    2 * b * (-⟪X,Y⟫_ℝ * a) ≤ d + b^2 * r * ‖Y‖^2 * a := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,zero_mul] at he
    rcases mul_eq_zero.mp he with hX|hA
    · have hh := norm_eq_zero.mp (sq_eq_zero_iff.mp hX)
      simpa [hh,← h] using hd
    · simpa [hA] using hd
  have hh := mul_nonneg (sq_nonneg ‖X + (b*r) • Y‖) ha
  rw [norm_add_sq_real,norm_smul,real_inner_smul_right,mul_pow,Real.norm_eq_abs,sq_abs] at hh
  apply le_of_mul_le_mul_left _ h
  linarith only [hh,he]

private theorem relative_weight (v w q : Velocity) :
    ‖v-w‖ ^ 3 * ‖cross v q‖ ^ 2 ≤
      8 * bracket w ^ 3 * ‖q‖ ^ 2 * bracket v ^ 5 := by
  have hv := bracket_pos v
  have hw := bracket_pos w
  have h₁ : ‖v-w‖ ≤ 2 * bracket v * bracket w := by
    apply (norm_sub_le v w).trans
    nlinarith only [norm_le_bracket v,norm_le_bracket w,
      mul_le_mul_of_nonneg_left (bracket_ge_one v) hw.le,
      mul_le_mul_of_nonneg_left (bracket_ge_one w) hv.le]
  have h₂ := (norm_cross_le v q).trans
    (mul_le_mul_of_nonneg_right (norm_le_bracket v) (norm_nonneg _))
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 3)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (by positivity) (by positivity)).trans_eq (by ring)

def sectionLoss (f : Velocity → ℝ) (w : Velocity) :=
  ∫ v, landauDissipationDensity f (v,w)

private theorem probe_bound (hp : ∀ v, 0 < f v) (w q v : Velocity) (b : ℝ) :
    2 * b * (probe f (maxwellianScore f) w q v * f w) ≤
      landauDissipationDensity f (v,w) +
        (8 * b ^ 2 * bracket w ^ 3 * ‖q‖ ^ 2 * f w) * (bracket v ^ 5 * f v) := by
  have hd : 0 ≤ landauDissipationDensity f (v,w) :=
    mul_nonneg (mul_nonneg (coulomb_nonneg _ _) (hp v).le) (hp w).le
  have he : ‖difference (maxwellianScore f) (v,w)‖ ^ 2 * (f v * f w) =
      ‖v-w‖ ^ 3 * landauDissipationDensity f (v,w) := by
    rw [← mul_assoc]
    exact continuumPairDensity_eq_dissipation f (v,w)
  rw [probe,mul_assoc (-⟪_,_⟫_ℝ)]
  refine (completion (b := b) _ _ (by positivity) (mul_nonneg (hp v).le (hp w).le) hd he).trans ?_
  have h := mul_le_mul_of_nonneg_left (relative_weight v w q)
    (mul_nonneg (sq_nonneg b) (mul_nonneg (hp v).le (hp w).le))
  linarith only [h]

theorem Data.probe_le (h : Data f (maxwellianScore f) D) (hz : Centered f (maxwellianScore f))
    (ha : (∫ v, angularMoment f (maxwellianScore f) v) = 0)
    (hi : Integrable (fun v => bracket v ^ 5 * f v))
    {w : Velocity} (hs : Integrable (fun v => landauDissipationDensity f (v,w)))
    (q : Velocity) (b : ℝ) :
    2 * b * (((∫ v, ⟪cross v (maxwellianScore f w),cross v q⟫_ℝ * f v) +
      ⟪q,mixedMap f (maxwellianScore f) w⟫_ℝ) * f w) ≤
    sectionLoss f w + (8 * b ^ 2 * bracket w ^ 3 * ‖q‖ ^ 2 * f w) * ∫ v, bracket v ^ 5 * f v := by
  obtain ⟨hj,he⟩ := h.probe_identity hz ha w q
  have hk := hi.const_mul (8 * b ^ 2 * bracket w ^ 3 * ‖q‖ ^ 2 * f w)
  have hu := integral_mono ((hj.mul_const (f w)).const_mul (2*b))
    (hs.add'' hk) (fun v => probe_bound h.pos w q v b)
  rwa [integral_const_mul,integral_mul_const,he,integral_add hs hk,integral_const_mul] at hu

end FengWangKac.Continuum
