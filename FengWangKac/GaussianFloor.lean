import FengWangKac.LandauCoefficients
import FengWangKac.SpatialProfile

/-!
# A uniform lower bound once the logarithmic gradient is controlled

Unit mass and an integrable majorant provide a point of uniformly positive
density in a fixed ball. Integrating the logarithmic gradient from that
point gives the lower Gaussian bound. This argument is used only downstream
of the gradient estimate, so the independent barriers of Section 2.1 are
still available when proving the gradient estimate itself.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped Topology

namespace FengWangKac

private theorem envelope_tail {g : Velocity → ℝ} (hg : Integrable g) :
    ∃ R : ℝ, 0 ≤ R ∧ (∫ v in {v | R < ‖v‖}, g v) < 1 / 2 := by
  let S (n : ℕ) : Set Velocity := {v | n < ‖v‖}
  have hs : Antitone S := by
    intro n m h v hv
    change (n : ℝ) < ‖v‖
    exact lt_of_le_of_lt (Nat.cast_le.mpr h) (show (m : ℝ) < ‖v‖ from hv)
  have h0 : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v h
    obtain ⟨n,hn⟩ := exists_nat_gt ‖v‖
    exact hn.not_ge (le_of_lt (show (n : ℝ) < ‖v‖ from mem_iInter.mp h n))
  have ht := tendsto_setIntegral_of_antitone (s := S)
    (fun n => measurableSet_lt measurable_const measurable_id.norm) hs ⟨0,hg.integrableOn⟩
  rw [h0, setIntegral_empty] at ht
  obtain ⟨n,h⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨n, Nat.cast_nonneg _, h⟩

theorem density_point_of_envelope {g : Velocity → ℝ} (hg : Integrable g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ f : Velocity → ℝ, (∫ v, f v) = 1 →
      (∀ᵐ v ∂volume, f v ≤ g v) → ∃ w : Velocity, ‖w‖ ≤ R ∧ maxwellian w / 2 ≤ f w := by
  obtain ⟨R,hR,ht⟩ := envelope_tail hg
  refine ⟨R,hR,fun f hm hf => ?_⟩
  by_contra! h
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hM := (Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)).div_const
    (2 : ℝ)
  have hs : MeasurableSet {v : Velocity | R < ‖v‖} :=
    measurableSet_lt measurable_const measurable_id.norm
  have hle := integral_mono_ae hi (hM.add (hg.indicator hs)) (by
    filter_upwards [hf] with v hv
    rw [Pi.add_apply]
    by_cases hr : R < ‖v‖
    · rw [indicator_of_mem (show v ∈ {v : Velocity | R < ‖v‖} from hr)]
      exact hv.trans (le_add_of_nonneg_left (half_pos (maxwellian_pos v)).le)
    · rw [indicator_of_notMem (show v ∉ {v : Velocity | R < ‖v‖} from hr), add_zero]
      exact (h v (le_of_not_gt hr)).le)
  simp only [Pi.add_apply] at hle
  rw [hm, integral_add hM (hg.indicator hs), integral_indicator hs, integral_div,
    integral_maxwellian] at hle
  linarith only [ht,hle]


/-- A common Gaussian profile from a Gaussian majorant and a uniform
logarithmic gradient bound. The constants are independent of the density. -/
theorem profile_of_log_gradient {A α G : ℝ} (hA : 0 < A) (hα : 0 < α) (hG : 0 < G) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ v, 0 < f v) →
      (∫ v, f v) = 1 → (∀ᵐ v ∂volume, f v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      Differentiable ℝ (logDensity f) → (∀ v, ‖logGradient f v‖ ≤ G * bracket v) →
      GaussianProfile l U f := by
  obtain ⟨R,_,hw⟩ := density_point_of_envelope ((gaussian_integrable_velocity hα).const_mul A)
  let d := exp (-log maxwellianScale - R ^ 2 / 2 - log 2 - 2 * G * (1 + R ^ 2))
  have hd : 0 < d := exp_pos _
  refine ⟨min d α, lt_min hd hα, max (2 * G) A, hA.trans_le (le_max_right _ _), ?_⟩
  intro f hp hm hu hl hg
  obtain ⟨w, hwr, hwf⟩ := hw f hm hu
  have hlo (v : Velocity) : d * exp (-(2 * G) * ‖v‖ ^ 2) ≤ f v := by
    have hlog := Real.log_le_log (half_pos (maxwellian_pos w)) hwf
    rw [log_div (maxwellian_pos w).ne' (by norm_num), log_maxwellian] at hlog
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hwr 2
    unfold d
    rw [← exp_add, ← Real.le_log_iff_exp_le (hp v)]
    linarith only [hlog, hsq, mul_le_mul_of_nonneg_left hsq hG.le,
      logDensity_sub_le hG.le hl hg v w]
  refine ⟨⟨hp,hm⟩, ?_, ?_⟩
  · filter_upwards with v
    exact le_trans (mul_le_mul (min_le_left _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _)))
      (exp_pos _).le hd.le) (hlo v)
  · filter_upwards [hu] with v hv
    exact hv.trans (mul_le_mul (le_max_right _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _)))
      (exp_pos _).le (hA.le.trans (le_max_right _ _)))

end FengWangKac
