import FengWangKac.MomentGrowthKernel

/-!
# Integrated upper bound for the ordered pair majorant

The translated inverse-square singularity on a ball of radius R/⟨v⟩
has integral proportional to R/⟨v⟩. Its contribution can thus be
absorbed for large velocities. All constants depend only on the order
and the supremum norm.
-/

noncomputable section
open MeasureTheory Real Metric Set

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ} {K R : ℝ} {n : ℕ}

/-- The high moment is used only for integrability, with no prescribed bound. -/
structure Data (n : ℕ) (K : ℝ) (f : Velocity → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ v, 0 ≤ f v
  bounded : ∀ v, f v ≤ K
  mass : (∫ v, f v) = 1
  energy : (∫ v, ‖v‖ ^ 2 * f v) = 3
  moment : Integrable (fun v => bracket v ^ (n+3) * f v)

theorem Data.K_nonneg (h : Data n K f) : 0 ≤ K := (h.nonneg 0).trans (h.bounded 0)

theorem Data.integrable (h : Data n K f) : Integrable f :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem Data.lower_moment (h : Data n K f) {k : ℕ} (hk : k ≤ n+3) :
    Integrable (fun v => bracket v ^ k * f v) := by
  have hc : Continuous bracket := by unfold bracket; fun_prop
  refine h.moment.mono' ((hc.pow _).mul h.continuous).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (pow_pos (bracket_pos _) _).le (h.nonneg v))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) hk) (h.nonneg v)

theorem Data.second (h : Data n K f) : (∫ v, bracket v ^ 2 * f v) = 4 := by
  have he : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    Integrable.of_integral_ne_zero (h.energy.trans_ne (by norm_num))
  simp only [bracket_sq,add_mul,one_mul]
  rw [integral_add h.integrable he,h.mass,h.energy]
  norm_num

theorem Data.singular_bound (h : Data n K f) (hR : 0 < R) (v : Velocity) :
    Integrable (fun w => singular R (v-w) * f w) ∧
      (∫ w, singular R (v-w) * f w) ≤ K * (R * ∫ z, fluxSingularity z) := by
  have hs : Integrable (singular R) := integrable_inverse_square_ball R
  have hi : Integrable (fun w => singular R (v-w)) :=
    (integrable_comp_sub_left _ v).mpr hs
  have hb (w : Velocity) : singular R (v-w) * f w ≤ K * singular R (v-w) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h.bounded w) (singular_nonneg _ _)
  have ht : Integrable (fun w => singular R (v-w) * f w) := by
    refine (hi.const_mul K).mono' (hi.aestronglyMeasurable.mul h.integrable.aestronglyMeasurable) ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (mul_nonneg (singular_nonneg _ _) (h.nonneg _))]
    exact hb w
  refine ⟨ht,(integral_mono ht (hi.const_mul K) hb).trans_eq ?_⟩
  rw [integral_const_mul,integral_sub_left_eq_self (singular R),singular_mass hR]

def radius (n : ℕ) := 64 * ((n : ℝ) + 3)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def gain (n : ℕ) (K : ℝ) :=
  2 * ((n:ℝ) + 3) * radius n ^ 2 * K * ∫ z, fluxSingularity z

def bound (n : ℕ) (K : ℝ) := |gain n K| * (8 * |gain n K|) ^ n

theorem bound_nonneg (n : ℕ) (K : ℝ) : 0 ≤ bound n K := by unfold bound; positivity

private theorem absorb (n : ℕ) (K : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ (n+1) * (2 * ((n:ℝ) + 3) *
      (4 / radius n + radius n * (K * (radius n / r * ∫ z, fluxSingularity z))) - 1 / 4)
      ≤ bound n K := by
  have hc : 2 * ((n:ℝ) + 3) * (4 / radius n) = 1 / 8 := by
    unfold radius
    field_simp
    norm_num
  rw [mul_add (2 * ((n:ℝ) + 3)),hc]
  have he : r ^ (n+1) * (1/8 + 2 * ((n:ℝ) + 3) *
      (radius n * (K * (radius n / r * ∫ z, fluxSingularity z))) - 1 / 4) =
      (gain n K - r / 8) * r ^ n := by
    rw [pow_succ,gain]
    field_simp
    ring
  rw [he]
  rcases le_total r (8 * |gain n K|) with h | h
  · exact mul_le_mul (by linarith only [hr,le_abs_self (gain n K)])
      (pow_le_pow_left₀ hr.le h n) (by positivity) (abs_nonneg _)
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [h,le_abs_self (gain n K)] : gain n K - r / 8 ≤ 0)
      (pow_pos hr n).le).trans (bound_nonneg _ _)

theorem Data.major_bound (h : Data n K f) (v : Velocity) :
    Integrable (fun w => major n (radius n) v w * f w) ∧
    (∫ w, major n (radius n) v w * f w) ≤ bound n K := by
  let r := bracket v
  let R := radius n
  have hr := bracket_pos v
  have hR := radius_pos n
  obtain ⟨hi,hh⟩ := h.singular_bound (div_pos hR hr) v
  have he : Integrable (fun w => bracket w ^ 2 * f w) := h.lower_moment (by omega)
  have ha := (he.div_const R).add'' (hi.const_mul R)
  have hb := ha.const_mul (2 * ((n:ℝ) + 3))
  have eq (w : Velocity) : major n (radius n) v w * f w =
      r ^ (n+1) * (2 * ((n:ℝ) + 3) * (bracket w ^ 2 * f w / R +
        R * (singular (R/r) (v-w) * f w)) - (1/4) * f w) := by
    unfold major r R
    ring
  simp_rw [eq]
  refine ⟨(hb.sub' (h.integrable.const_mul _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hb (h.integrable.const_mul _),integral_const_mul,
    integral_const_mul,integral_add (he.div_const _) (hi.const_mul _),integral_div,
    integral_const_mul,h.second,h.mass,mul_one]
  refine le_trans ?_ (absorb n K hr)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hR.le))
      (by positivity)) _) (pow_pos hr _).le

end FengWangKac.MomentGrowth
