import FengWangKac.ContinuumBasic

/-!
# Cutting off the relative velocity in the dissipation estimate

The unweighted pair form is the Landau integrand multiplied by the
cubed relative speed, including at coincident velocities. On the
complement of the cutoff, the two Gaussian factors supply both an
exponential tail in the cutoff radius and an integrable pair envelope.
-/

noncomputable section
open Real
open scoped InnerProductSpace

namespace FengWangKac

theorem continuumPairDensity_eq_dissipation (f : Velocity → ℝ) (x : Velocity × Velocity) :
    continuumPairDensity f x = ‖x.1 - x.2‖ ^ 3 * landauDissipationDensity f x := by
  simp only [continuumPairDensity, landauDissipationDensity, maxwellianScore,
    coulomb_quadratic, ← mul_assoc]
  by_cases h : x.1 - x.2 = 0
  · simp [h]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h))]

namespace DissipationCutoff

def envelope (d : ℝ) (x : Velocity × Velocity) :=
  exp (-d * ‖x.1‖ ^ 2) * exp (-d * ‖x.2‖ ^ 2)

def coefficient (L D d : ℝ) := 4 * D ^ 2 * L ^ 2 * (exp (2 * d) / d) ^ 2

variable {d L D R : ℝ} {f : Velocity → ℝ}

theorem coefficient_nonneg (L D d : ℝ) : 0 ≤ coefficient L D d := by
  unfold coefficient
  positivity

private theorem diff_sq (p q : Velocity) :
    ‖p - q‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p q) 2).trans
  nlinarith only [sq_nonneg (‖p‖ - ‖q‖)]

private theorem cross_bound (hs : ∀ v, ‖maxwellianScore f v‖ ≤ D * bracket v) (v w : Velocity) :
    ‖cross (v - w) (maxwellianScore f v - maxwellianScore f w)‖ ^ 2 ≤
      4 * D ^ 2 * (2 + (‖v‖ ^ 2 + ‖w‖ ^ 2)) ^ 2 := by
  have h₁ : ‖v - w‖ ^ 2 ≤ 2 * (2 + (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
    linarith only [diff_sq v w]
  have h₂ : ‖maxwellianScore f v - maxwellianScore f w‖ ^ 2 ≤
      2 * D ^ 2 * (2 + (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
    apply (diff_sq _ _).trans
    have hv := pow_le_pow_left₀ (norm_nonneg _) (hs v) 2
    have hw := pow_le_pow_left₀ (norm_nonneg _) (hs w) 2
    rw [mul_pow, bracket_sq] at hv hw
    linarith only [hv,hw]
  rw [cross_norm_sq]
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  exact (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans_eq (by ring)

private theorem absorb_growth (hd : 0 < d) {s : ℝ} (hr : R ^ 2 ≤ s) :
    (2 + s) ^ 2 * exp (-(4 * d) * s) ≤
      (exp (2 * d) / d) ^ 2 * exp (-d * R ^ 2) * exp (-d * s) := by
  have hs := (sq_nonneg _).trans hr
  have hb : 2 + s ≤ exp (d * (2 + s)) / d := by
    rw [le_div_iff₀ hd]
    linarith only [add_one_le_exp (d * (2 + s))]
  calc
    _ ≤ (exp (d * (2 + s)) / d) ^ 2 * exp (-(4 * d) * s) := by gcongr
    _ = (exp (2 * d) / d) ^ 2 * exp (-d * s) * exp (-d * s) := by
      rw [div_pow, div_pow, ← exp_nat_mul, ← exp_nat_mul, div_mul_eq_mul_div,
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add, ← exp_add]
      norm_num
      ring_nf
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hd.le)))
        (sq_nonneg _)) (exp_pos _).le

private theorem tail (hd : 0 < d) (hL : 0 < L) (hp : ∀ v, 0 < f v)
    (hs : ∀ v, ‖maxwellianScore f v‖ ≤ D * bracket v) (x : Velocity × Velocity)
    (hx : f x.1 ≤ L * exp (-(4 * d) * ‖x.1‖ ^ 2))
    (hy : f x.2 ≤ L * exp (-(4 * d) * ‖x.2‖ ^ 2))
    (hr : R ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) :
    continuumPairDensity f x ≤ coefficient L D d * exp (-d * R ^ 2) * envelope d x := by
  have h₁ := cross_bound hs x.1 x.2
  have h₂ := mul_le_mul hx hy (hp _).le (by positivity)
  rw [continuumPairDensity, mul_assoc]
  apply (mul_le_mul h₁ h₂ (mul_nonneg (hp _).le (hp _).le) (by positivity)).trans
  rw [mul_mul_mul_comm L _ L _, ← exp_add, ← mul_add, ← sq]
  calc
    _ = 4 * D ^ 2 * L ^ 2 * ((2 + (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)) ^ 2 *
        exp (-(4 * d) * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (absorb_growth hd hr)
      (by positivity : 0 ≤ 4 * D ^ 2 * L ^ 2)).trans_eq (by
        rw [coefficient,envelope,← exp_add,← mul_add]
        ring)

/-- Pointwise cutoff bound, with no division by the relative speed. -/
theorem pointwise (hd : 0 < d) (hL : 0 < L) (hp : ∀ v, 0 < f v)
    (hs : ∀ v, ‖maxwellianScore f v‖ ≤ D * bracket v) (x : Velocity × Velocity)
    (hx : f x.1 ≤ L * exp (-(4 * d) * ‖x.1‖ ^ 2))
    (hy : f x.2 ≤ L * exp (-(4 * d) * ‖x.2‖ ^ 2)) (hR : 0 < R) :
    continuumPairDensity f x ≤ 8 * R ^ 3 * landauDissipationDensity f x +
      coefficient L D d * exp (-d * R ^ 2) * envelope d x := by
  have hn : 0 ≤ landauDissipationDensity f x :=
    mul_nonneg (mul_nonneg (coulomb_nonneg _ _) (hp _).le) (hp _).le
  rcases le_total ‖x.1 - x.2‖ (2 * R) with h | h
  · have hc := coefficient_nonneg L D d
    have he : 0 ≤ envelope d x := by unfold envelope; positivity
    rw [continuumPairDensity_eq_dissipation]
    apply le_add_of_le_of_nonneg _ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hn
    exact (pow_le_pow_left₀ (norm_nonneg _) h 3).trans_eq (by ring)
  · apply le_add_of_nonneg_of_le (by positivity)
    refine tail hd hL hp hs x hx hy ?_
    nlinarith only [diff_sq x.1 x.2, pow_le_pow_left₀ (by positivity) h 2, sq_nonneg R]

end DissipationCutoff
end FengWangKac
