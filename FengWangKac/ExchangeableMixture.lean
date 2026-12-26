import FengWangKac.Conservation

/-!
# Time translation and convexity for the Kac weak equation

These closure properties of weak solutions make it possible to use uniqueness
after restarting an evolution or taking a convex combination of initial laws.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace FengWangKac.IsWeakKacSolution

variable {N : ℕ} {F G : ℝ → Configuration N → ℝ}

/-- Restart the autonomous master equation at any nonnegative time. -/
theorem shift (h : IsWeakKacSolution F) {s : ℝ} (hs : 0 ≤ s) :
    IsWeakKacSolution (fun t => F (s + t)) := by
  refine ⟨fun _ ht => h.nonneg _ (add_nonneg hs ht),
    fun _ ht => h.mass _ (add_nonneg hs ht), ?_⟩
  intro φ hφ hc t ht
  let g := fun u => ∫ V, kacGenerator φ V * F u V
  obtain ⟨h₁, hi, he⟩ := h.weak φ hφ hc _ (add_nonneg hs ht)
  obtain ⟨_, hi₀, he₀⟩ := h.weak φ hφ hc s hs
  refine ⟨?_, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at h₁ ⊢
    filter_upwards [(measurePreserving_add_left volume s).quasiMeasurePreserving.ae h₁]
      with u hu hmem
    exact hu ⟨add_nonneg hs hmem.1, add_le_add_left hmem.2 _⟩
  · have hst : IntervalIntegrable g volume s (s + t) := hi₀.symm.trans hi
    simpa only [sub_self, add_sub_cancel_left] using hst.comp_add_left s
  · change (∫ V, φ V * F (s + t) V) =
      (∫ V, φ V * F (s + 0) V) + ∫ u in (0 : ℝ)..t, g (s + u)
    rw [intervalIntegral.integral_comp_add_left, add_zero, he, he₀,
      ← intervalIntegral.integral_interval_sub_left hi hi₀]
    ring

private theorem integrable_test {φ D : Configuration N → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hi : Integrable D) :
    Integrable (fun V => φ V * D V) := by
  obtain ⟨B, hB⟩ := (show IsCompact (tsupport φ) from hc).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  refine hi.bdd_mul hφ.continuous.aestronglyMeasurable ⟨max B 0, fun V => ?_⟩
  by_cases hx : φ V = 0
  · simp [hx]
  exact (hB V (subset_tsupport φ hx)).trans (le_max_left _ _)

private theorem integral_mix {φ D E : Configuration N → ℝ}
    (iD : Integrable (fun V => φ V * D V)) (iE : Integrable (fun V => φ V * E V))
    (a b : ℝ) :
    Integrable (fun V => φ V * (a * D V + b * E V)) ∧
    (∫ V, φ V * (a * D V + b * E V)) = a * (∫ V, φ V * D V) + b * ∫ V, φ V * E V := by
  have he : (fun V => φ V * (a * D V + b * E V)) =
      fun V => a * (φ V * D V) + b * (φ V * E V) := by funext V; ring
  rw [he, integral_add (iD.const_mul a) (iE.const_mul b), integral_const_mul, integral_const_mul]
  exact ⟨(iD.const_mul a).add (iE.const_mul b), rfl⟩

set_option maxHeartbeats 500000 in
/-- A convex combination of density solutions solves the same linear equation. -/
theorem mix (h : IsWeakKacSolution F) (k : IsWeakKacSolution G) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsWeakKacSolution (fun t V => a * F t V + b * G t V) := by
  constructor
  · intro t ht
    filter_upwards [h.nonneg t ht, k.nonneg t ht] with V hf hg
    exact add_nonneg (mul_nonneg ha hf) (mul_nonneg hb hg)
  · intro t ht
    rw [integral_add ((h.integrable ht).const_mul a) ((k.integrable ht).const_mul b),
      integral_const_mul, integral_const_mul, h.mass t ht, k.mass t ht, mul_one, mul_one, hab]
  · intro φ hφ hc t ht
    obtain ⟨hF, iF, eF⟩ := h.weak φ hφ hc t ht
    obtain ⟨hG, iG, eG⟩ := k.weak φ hφ hc t ht
    have he : (fun s => ∫ V, kacGenerator φ V * (a * F s V + b * G s V)) =ᵐ[volume.restrict (uIoc 0 t)]
        (fun s => a * (∫ V, kacGenerator φ V * F s V) + b * ∫ V, kacGenerator φ V * G s V) := by
      rw [uIoc_of_le ht]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hF,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hG] with s hf hg
      exact (integral_mix hf hg a b).2
    refine ⟨?_, ((iF.const_mul a).add (iG.const_mul b)).congr_ae he.symm, ?_⟩
    · filter_upwards [hF, hG] with s hf hg
      exact (integral_mix hf hg a b).1
    · have htest (u : ℝ) (hu : 0 ≤ u) := (integral_mix
        (integrable_test hφ hc (h.integrable hu)) (integrable_test hφ hc (k.integrable hu)) a b).2
      rw [htest t ht, htest 0 le_rfl, intervalIntegral.integral_congr_ae_restrict he,
        intervalIntegral.integral_add (iF.const_mul a) (iG.const_mul b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, eF, eG]
      ring

end FengWangKac.IsWeakKacSolution
