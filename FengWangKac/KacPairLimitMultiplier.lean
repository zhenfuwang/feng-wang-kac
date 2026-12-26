import FengWangKac.MollifiedScore

/-!
# Scalar factors in the localized entropy production

On the compact support of the test the mollified density is bounded
below uniformly in the scale. Both the reciprocal and the logarithm
can therefore be used as bounded multipliers of the L² fields.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.KacPairLimit

variable {N : ℕ} {F χ : Configuration N → ℝ} {K : Set (Configuration N)}
  {a C R : ℝ}

def inverseFactor (χ F : Configuration N → ℝ) (V : Configuration N) :=
  χ V * (F V)⁻¹

def logFactor (K : Set (Configuration N)) (F : Configuration N → ℝ) :=
  K.indicator fun V => log (F V) + 1

structure Multiplier (c : ℕ → Configuration N → ℝ) (d : Configuration N → ℝ)
    (T : ℝ) : Prop where
  measurable : ∀ n, AEMeasurable (c n) volume
  bound : ∀ n, ∀ᵐ V ∂volume, |c n V| ≤ T
  limit : ∀ᵐ V ∂volume, Tendsto (fun n => c n V) atTop (𝓝 (d V))

theorem inverse_multiplier (ha : 0 < a) (hR : 0 ≤ R)
    (hχ : Continuous χ) (hk : tsupport χ ⊆ K) (hu : ∀ V, ‖χ V‖ ≤ R)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 < F V)
    (hb : ∀ n, ∀ V ∈ K, a ≤ particleMollify n F V ∧ particleMollify n F V ≤ C) :
    Multiplier (fun n => inverseFactor χ (particleMollify n F)) (inverseFactor χ F) (R * a⁻¹) := by
  constructor
  · intro n
    exact (hχ.measurable.mul (particleMollify_smooth hi.locallyIntegrable n).continuous.measurable.inv).aemeasurable
  · intro n
    filter_upwards with V
    by_cases hv : V ∈ K
    · have h := (hb n V hv).1
      rw [inverseFactor,abs_mul,abs_inv,abs_of_pos (ha.trans_le h)]
      exact mul_le_mul (hu V) (inv_anti₀ ha h)
        (inv_nonneg.mpr (ha.le.trans h)) hR
    · have hz := image_eq_zero_of_notMem_tsupport (show V ∉ tsupport χ from fun x => hv (hk x))
      rw [inverseFactor,hz,zero_mul,abs_zero]
      positivity
  · filter_upwards [hp,particleMollify_ae_tendsto hi.locallyIntegrable] with V hv he
    exact tendsto_const_nhds.mul (he.inv₀ hv.ne')

theorem log_multiplier (ha : 0 < a) (hK : IsCompact K)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 < F V)
    (hb : ∀ n, ∀ V ∈ K, a ≤ particleMollify n F V ∧ particleMollify n F V ≤ C) :
    Multiplier (fun n => logFactor K (particleMollify n F)) (logFactor K F)
      (|log a| + |log C| + 1) := by
  constructor
  · intro n
    have hm := (particleMollify_smooth hi.locallyIntegrable n).continuous.measurable
    exact ((hm.log.add measurable_const).indicator hK.measurableSet).aemeasurable
  · intro n
    filter_upwards with V
    by_cases hv : V ∈ K
    · obtain ⟨h₁,h₂⟩ := hb n V hv
      have h₃ := log_le_log ha h₁
      have h₄ := log_le_log (ha.trans_le h₁) h₂
      rw [logFactor,indicator_of_mem hv,abs_le]
      constructor <;> linarith [neg_abs_le (log a),le_abs_self (log C),abs_nonneg (log a),
        abs_nonneg (log C)]
    · rw [logFactor,indicator_of_notMem hv,abs_zero]
      positivity
  · filter_upwards [hp,particleMollify_ae_tendsto hi.locallyIntegrable] with V hv he
    by_cases h : V ∈ K
    · simp only [logFactor,indicator_of_mem h]
      exact ((continuousAt_log hv.ne').tendsto.comp he).add tendsto_const_nhds
    · simp only [logFactor,indicator_of_notMem h]
      exact tendsto_const_nhds

end FengWangKac.KacPairLimit
