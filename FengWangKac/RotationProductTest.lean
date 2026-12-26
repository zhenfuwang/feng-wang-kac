import FengWangKac.RotationCutoffCost

/-! # Integrable tests on a product of compact velocity supports -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.Rotation

theorem Weight.int_pair {w v : Velocity → ℝ} (hw : Weight w) (hv : Weight v)
    {g : Velocity × Velocity → ℝ} (hg : Continuous g) :
    Integrable (fun z : Velocity × Velocity => w z.1 * (v z.2 * g z)) (volume.prod volume) := by
  have hc : IsCompact (tsupport w ×ˢ tsupport v) :=
    IsCompact.prod hw.compact hv.compact
  have h := (hw.smooth.continuous.comp continuous_fst).mul
    ((hv.smooth.continuous.comp continuous_snd).mul hg)
  refine h.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hc ?_)
  intro z hz
  exact ⟨subset_tsupport w (show w z.1 ≠ 0 from fun he => hz (by simp [he])),
    subset_tsupport v (show v z.2 ≠ 0 from fun he => hz (by simp [he]))⟩

theorem Weight.pair_test {w v : Velocity → ℝ} (hw : Weight w) (hv : Weight v)
    {g : Velocity × Velocity → ℝ} (hg : Continuous g) :
    (∫ c, ∫ r, w c * (v r * g (c,r))) =
      (∫ r, v r * (∫ c, w c * g (c,r))) := by
  rw [integral_integral_swap (hw.int_pair hv hg)]
  simp_rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun r =>
    integral_congr_ae (ae_of_all _ fun c => mul_left_comm _ _ _))

end FengWangKac.Rotation
