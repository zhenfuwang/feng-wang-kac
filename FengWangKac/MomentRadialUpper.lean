import FengWangKac.FluxMean
import FengWangKac.BarrierLandau

/-!
# Radial decay from the fifth moment

After using the radial cancellation, multiplication by the Japanese
bracket leaves a term bounded by ⟨w⟩³ / |v-w|. Splitting at
|v-w|⁻¹ = ⟨w⟩² costs only the fifth moment and a locally integrable
inverse power of order 5/2 in three dimensions.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac

namespace MomentRadial

def singularity : Velocity → ℝ :=
  (ball (0 : Velocity) 1).indicator (fun z => ‖z‖ ^ (-(5 : ℝ) / 2))

theorem singularity_nonneg (z : Velocity) : 0 ≤ singularity z :=
  indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

theorem singularity_integrable : Integrable singularity := by
  let g := (Iio 1).indicator (fun r : ℝ => r ^ (-(5 : ℝ) / 2))
  have he : singularity = fun z => g ‖z‖ := by
    ext z
    simp [singularity, g, indicator, mem_ball]
  rw [he, integrable_fun_norm_addHaar]
  have hi : IntegrableOn (fun r : ℝ => r ^ (-(1 : ℝ) / 2)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  refine (hi.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases h : r < 1
  · simp only [indicator_of_mem (show r ∈ Ioo 0 1 from ⟨hr',h⟩), g,
      indicator_of_mem (show r ∈ Iio 1 from h), smul_eq_mul]
    simp only [Velocity, finrank_euclideanSpace_fin, Nat.reduceSub]
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr']
    norm_num
  · simp [g,h]

private theorem near {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) :
    b ^ 3 / d ≤ b ^ 5 + d ^ (-(5 : ℝ) / 2) := by
  rw [div_eq_mul_inv]
  rcases le_total d⁻¹ (b ^ 2) with h | h
  · refine le_add_of_le_of_nonneg ?_ (Real.rpow_nonneg hd.le _)
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hb 3)).trans_eq (by ring)
  · have h' : b ≤ d ^ (-(1 : ℝ) / 2) := by
      apply le_of_sq_le_sq _ (Real.rpow_nonneg hd.le _)
      rw [← Real.rpow_mul_natCast hd.le, show -(1 : ℝ) / 2 * ↑(2 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one]
      exact h
    refine le_add_of_nonneg_of_le (pow_nonneg hb _) ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h' 3) (inv_nonneg.mpr hd.le)).trans_eq ?_
    rw [← Real.rpow_neg_one, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
    norm_num

private theorem velocity_bound (w : Velocity) {z : Velocity} (hz : 0 < ‖z‖) :
    bracket w ^ 3 / ‖z‖ ≤ bracket w ^ 5 + singularity z := by
  by_cases hd : ‖z‖ < 1
  · have h : z ∈ ball (0 : Velocity) 1 := by simpa using hd
    rw [singularity, indicator_of_mem h]
    exact near (bracket_pos w).le hz
  · exact le_add_of_le_of_nonneg ((div_le_self (pow_pos (bracket_pos w) _).le
      (le_of_not_gt hd)).trans (pow_le_pow_right₀ (bracket_ge_one w) (by decide)))
      (singularity_nonneg _)

private theorem radial_bound {n : ℕ} (hn : 5 ≤ n) {v w : Velocity} (hne : v ≠ w) :
    bracket v * ⟪v,coulomb (v-w) v⟫_ℝ ≤ 2 * bracket w ^ n + singularity (v-w) := by
  have hd := norm_sub_pos_iff.mpr hne
  have he : cross (v-w) v = cross (v-w) w :=
    sub_eq_zero.mp (by rw [← map_sub, cross_self_eq_zero])
  have hq : ⟪v,coulomb (v-w) v⟫_ℝ ≤ bracket w ^ 2 / ‖v-w‖ := by
    rw [coulomb_quadratic, he, ← coulomb_quadratic]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    refine (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc, ← sq, bracket_sq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.le
  refine (mul_le_mul (bracket_le_dist_add v w) hq (coulomb_nonneg _ _)
    (add_nonneg hd.le (bracket_pos w).le)).trans ?_
  rw [show (‖v-w‖ + bracket w) * (bracket w ^ 2 / ‖v-w‖) =
    bracket w ^ 2 + bracket w ^ 3 / ‖v-w‖ by field_simp]
  have h₁ := pow_le_pow_right₀ (bracket_ge_one w) hn
  have h₂ := pow_le_pow_right₀ (bracket_ge_one w) (le_trans (by decide : 2 ≤ 5) hn)
  linarith only [h₁, h₂, velocity_bound w hd]

/-- A common upper coefficient for all densities and moment orders at least five. -/
def coefficient (K M : ℝ) := 2 * M + K * ∫ z, singularity z

theorem coefficient_pos {K M : ℝ} (hK : 0 < K) (hM : 0 < M) : 0 < coefficient K M :=
  add_pos_of_pos_of_nonneg (mul_pos zero_lt_two hM)
    (mul_nonneg hK.le (integral_nonneg singularity_nonneg))

end MomentRadial

open MomentRadial

/-- The radial coefficient decays even without mass normalization. -/
theorem moment_radial_upper {K M : ℝ} {n : ℕ} {f : Velocity → ℝ}
    (hn : 5 ≤ n) (hf : ∀ w, 0 ≤ f w) (hu : ∀ w, f w ≤ K)
    (hi : Integrable (fun w => bracket w ^ n * f w))
    (hm : (∫ w, bracket w ^ n * f w) ≤ M) (v : Velocity) :
    landauQuadratic f v v ≤ MomentRadial.coefficient K M / bracket v := by
  have hs : Integrable (fun w => singularity (v-w)) :=
    (integrable_comp_sub_left singularity v).mpr singularity_integrable
  have hg := ((hi.const_mul 2).add'' (hs.const_mul K)).div_const (bracket v)
  refine (integral_mono_of_nonneg (ae_of_all _ fun w =>
    mul_nonneg (coulomb_nonneg _ _) (hf w)) hg ?_).trans ?_
  · filter_upwards [ae_velocity_ne v] with w hw
    rw [le_div_iff₀' (bracket_pos v), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (radial_bound hn hw) (hf w)).trans ?_
    rw [add_mul, mul_assoc, mul_comm (singularity _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hu w) (singularity_nonneg _))
  · rw [integral_div, integral_add (hi.const_mul 2) (hs.const_mul K), integral_const_mul,
      integral_const_mul, integral_sub_left_eq_self singularity]
    exact div_le_div_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hm zero_le_two) _)
      (bracket_pos v).le

end FengWangKac
