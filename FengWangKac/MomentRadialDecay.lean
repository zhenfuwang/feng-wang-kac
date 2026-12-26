import FengWangKac.MomentRadialUpper
import FengWangKac.MomentCoefficientUpper

/-!
# Trace and radial comparison under a fifth moment bound

The Coulomb trace equals twice the inverse separation. The tangent-line
bound for the reciprocal therefore gives a lower trace coefficient from
unit mass and any positive moment, without an upper density bound. The
combined frame estimate uses the supremum norm and a moment of order
five or higher.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {K M : ℝ} {n : ℕ} {f : Velocity → ℝ}

theorem coulomb_trace (z : Velocity) :
    (∑ i : Fin 3, ⟪EuclideanSpace.single i 1,
      coulomb z (EuclideanSpace.single i 1)⟫_ℝ) = 2 / ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : ∑ i, z i ^ 2 = ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [coulomb_quadratic, cross_norm_sq, EuclideanSpace.norm_single,
    norm_one, one_pow, mul_one, EuclideanSpace.inner_single_right, starRingEnd_apply,
    star_trivial, one_mul, ← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, hn]
  have h := norm_ne_zero_iff.mpr hz
  field_simp
  ring

/-- The trace identity includes the integrability of the Newtonian potential. -/
theorem frameTrace_eq_integral (v : Velocity)
    (hi : ∀ p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w))
    (S : DiffusionFrame) (hs : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    Integrable (fun w => 2 / ‖v-w‖ * f w) ∧ frameTrace S = ∫ w, 2 / ‖v-w‖ * f w := by
  let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  have he (w : Velocity) : 2 / ‖v-w‖ * f w =
      ∑ i : Fin 3, ⟪e i,coulomb (v-w) (e i)⟫_ℝ * f w := by
    rw [← sum_mul, ← coulomb_trace]
  simp_rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => hi (e i)), ?_⟩
  rw [frameTrace_eq_sum_basis, integral_finset_sum _ (fun i _ => hi (e i))]
  exact sum_congr rfl fun i _ => hs (e i)

private theorem trace_tangent (hn : n ≠ 0) (M : ℝ) {v w : Velocity} (hne : v ≠ w) :
    2 * M - bracket w ^ n ≤ M ^ 2 * bracket v / 2 * (2 / ‖v-w‖) := by
  have hw := bracket_pos w
  have hv := bracket_pos v
  have hd := norm_sub_pos_iff.mpr hne
  calc
    _ ≤ 2 * M - bracket w := sub_le_sub_left (le_self_pow₀ (bracket_ge_one w) hn) _
    _ ≤ M ^ 2 / bracket w := by
      rw [le_div_iff₀ hw]
      linarith only [sq_nonneg (M - bracket w)]
    _ = M ^ 2 * bracket v / (bracket v * bracket w) := by field_simp
    _ ≤ M ^ 2 * bracket v / ‖v-w‖ :=
      div_le_div_of_nonneg_left (by positivity) hd (norm_sub_le_brackets v w)
    _ = _ := by ring

/-- Unit mass and a positive moment suffice for the lower trace coefficient.
No bound on the density is needed when integrability is already known. -/
theorem moment_trace_lower (hM : 0 < M) (hn : n ≠ 0) (hf : ∀ w, 0 ≤ f w)
    (hm : (∫ w, f w) = 1) (hi : Integrable (fun w => bracket w ^ n * f w))
    (hb : (∫ w, bracket w ^ n * f w) ≤ M) (v : Velocity)
    (hq : ∀ p, Integrable (fun w => ⟪p,coulomb (v-w) p⟫_ℝ * f w))
    (S : DiffusionFrame) (hs : ∀ p, frameQuadratic S p = landauQuadratic f v p) :
    (2 / M) / bracket v ≤ frameTrace S := by
  have hfi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  obtain ⟨ht,he⟩ := frameTrace_eq_integral v hq S hs
  have hl : M ≤ (M ^ 2 * bracket v / 2) * frameTrace S := by
    rw [he, ← integral_const_mul]
    refine le_trans ?_ (integral_mono_ae ((hfi.const_mul (2 * M)).sub' hi)
      (ht.const_mul (M ^ 2 * bracket v / 2)) ?_)
    · rw [integral_sub (hfi.const_mul _) hi, integral_const_mul, hm]
      linarith only [hb]
    · filter_upwards [ae_velocity_ne v] with w hw
      rw [← sub_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (trace_tangent hn M hw) (hf _)
  have hv := bracket_pos v
  apply le_of_mul_le_mul_left _ (by positivity : 0 < M ^ 2 * bracket v / 2)
  refine le_trans (le_of_eq ?_) hl
  field_simp

/-- Both frame inputs for the exterior Gaussian comparison, with constants
chosen independently of the density. The fifth moment suffices. -/
theorem moment_radial_trace (hK : 0 < K) (hM : 0 < M) (hn : 5 ≤ n) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) →
      (∫ w, f w) = 1 → (∀ w, f w ≤ K) →
      Integrable (fun w => bracket w ^ n * f w) → (∫ w, bracket w ^ n * f w) ≤ M →
      ∀ (v : Velocity) (S : DiffusionFrame),
        (∀ p, frameQuadratic S p = landauQuadratic f v p) →
        frameQuadratic S v ≤ C / bracket v ∧ c / bracket v ≤ frameTrace S := by
  refine ⟨MomentRadial.coefficient K M, MomentRadial.coefficient_pos hK hM,
    2 / M, by positivity, ?_⟩
  intro f hf hm hu hi hb v S hs
  have hfi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hq := MomentCoefficient.kernel_integrable hK.le hfi hf hu v
  exact ⟨(hs v).trans_le (moment_radial_upper hn hf hu hi hb v),
    moment_trace_lower hM (by omega) hf hm hi hb v hq S hs⟩

end FengWangKac
