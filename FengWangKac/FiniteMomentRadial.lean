import FengWangKac.FluxEnvelope
import FengWangKac.BarrierLandau

/-!
# Radial and trace bounds before mass conservation

The longitudinal cancellation replaces the observation velocity by the
integration velocity. Near the collision diagonal, Young's inequality
separates the fourth moment from the integrable inverse square. Away
from it the fourth moment controls the entire integrand.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac.FiniteMoment

variable {g : Velocity → ℝ} {K M : ℝ} {n : ℕ}

/-- A uniform bound for one radial or unit quadratic form. -/
def coefficient (K M : ℝ) := M + K * ∫ z, fluxSingularity z

private theorem singular_nonneg (z : Velocity) : 0 ≤ fluxSingularity z :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem coefficient_pos (hK : 0 < K) (hM : 0 < M) : 0 < coefficient K M :=
  add_pos_of_pos_of_nonneg hM (mul_nonneg hK.le (integral_nonneg singular_nonneg))

private theorem radial_cancellation (v w : Velocity) :
    ⟪v,coulomb (v-w) v⟫_ℝ = ⟪w,coulomb (v-w) w⟫_ℝ := by
  have he : cross (v-w) v = cross (v-w) w := by
    rw [← sub_eq_zero,← map_sub,cross_self_eq_zero]
  rw [coulomb_quadratic,coulomb_quadratic,he]

private theorem kernel_le (x p : Velocity) : ⟪p,coulomb x p⟫_ℝ ≤ ‖p‖ ^ 2 / ‖x‖ := by
  rw [sq,mul_div_assoc]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)))

private theorem near_bound (b d : ℝ) : b ^ 2 / d ≤ b ^ 4 + (d ^ 2)⁻¹ := by
  rw [div_eq_mul_inv,← inv_pow]
  linarith only [sq_nonneg (b ^ 2 - d⁻¹),sq_nonneg (b ^ 2 + d⁻¹)]

private theorem majorant (hK : 0 < K) (hn : 4 ≤ n) (hg : ∀ w, 0 ≤ g w)
    (hb : ∀ w, g w ≤ K) (v w : Velocity) :
    bracket w ^ 2 / ‖v-w‖ * g w ≤
      bracket w ^ n * g w + K * fluxSingularity (v-w) := by
  rcases le_total ‖v-w‖ 1 with hd | hd
  · have hz : v-w ∈ closedBall (0 : Velocity) 1 := by simpa using hd
    rw [fluxSingularity,indicator_of_mem hz]
    refine (mul_le_mul_of_nonneg_right (near_bound _ _) (hg w)).trans ?_
    rw [add_mul,mul_comm ((‖v-w‖ ^ 2)⁻¹)]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (bracket_ge_one w) hn) (hg w))
      (mul_le_mul_of_nonneg_right (hb w) (by positivity))
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hK.le (singular_nonneg _))
    exact mul_le_mul_of_nonneg_right ((div_le_self (sq_nonneg _) hd).trans
      (pow_le_pow_right₀ (bracket_ge_one _) (le_trans (by decide : 2 ≤ 4) hn))) (hg _)

private theorem quadratic_le (hK : 0 < K) (hn : 4 ≤ n) (hg : ∀ w, 0 ≤ g w)
    (hb : ∀ w, g w ≤ K) (hi : Integrable (fun w => bracket w ^ n * g w))
    (hm : (∫ w, bracket w ^ n * g w) ≤ M) (v p : Velocity)
    (hp : p = v ∨ ‖p‖ = 1) : landauQuadratic g v p ≤ coefficient K M := by
  have hz : Integrable (fun w => fluxSingularity (v-w)) :=
    (integrable_comp_sub_left fluxSingularity v).mpr (integrable_inverse_square_ball 1)
  have hq (w : Velocity) : ⟪p,coulomb (v-w) p⟫_ℝ ≤ bracket w ^ 2 / ‖v-w‖ := by
    rcases hp with rfl | he
    · rw [radial_cancellation]
      exact (kernel_le _ _).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket _) 2) (norm_nonneg _))
    · exact (kernel_le _ _).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (he.trans_le (bracket_ge_one _)) 2) (norm_nonneg _))
  refine (integral_mono_of_nonneg (ae_of_all _ fun w =>
    mul_nonneg (coulomb_nonneg _ _) (hg w)) (hi.add (hz.const_mul K)) ?_).trans ?_
  · exact ae_of_all _ fun w => (mul_le_mul_of_nonneg_right (hq w) (hg w)).trans
      (majorant hK hn hg hb v w)
  · rw [integral_add' hi (hz.const_mul K),integral_const_mul,
      integral_sub_left_eq_self fluxSingularity,coefficient]
    exact add_le_add_right hm _

/-- No lower bound, normalization or decay assumption on g is needed. -/
theorem radial_trace (hK : 0 < K) (hn : 4 ≤ n) (hg : ∀ w, 0 ≤ g w)
    (hb : ∀ w, g w ≤ K) (hi : Integrable (fun w => bracket w ^ n * g w))
    (hm : (∫ w, bracket w ^ n * g w) ≤ M)
    (v : Velocity) (S : DiffusionFrame) (hs : ∀ p, frameQuadratic S p = landauQuadratic g v p) :
    frameQuadratic S v ≤ coefficient K M ∧ frameTrace S ≤ 3 * coefficient K M := by
  rw [hs,frameTrace_eq_sum_basis]
  refine ⟨quadratic_le hK hn hg hb hi hm v v (Or.inl rfl),?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, coefficient K M := by
      apply Finset.sum_le_sum
      intro i _
      rw [hs]
      exact quadratic_le hK hn hg hb hi hm _ _ (Or.inr (by simp))
    _ = _ := by simp

end FengWangKac.FiniteMoment
