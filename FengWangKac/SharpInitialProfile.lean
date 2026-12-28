import FengWangKac.SharpPositiveReference

/-! # Gaussian bounds at time zero from the positive-time reference estimates -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

variable {l U G H : ℝ}

theorem initial_profile (h : IsLandauSolution u) (h₀ : PositiveDensity (u 0))
    (hs : ∀ t, 0 < t → Slice l U G H (u t)) : GaussianProfile l U (u 0) := by
  have hb (v : Velocity) :
      l * exp (-U * ‖v‖^2) ≤ u 0 v ∧ u 0 v ≤ U * exp (-l * ‖v‖^2) := by
    have ht : ContinuousOn (fun t => u t v) (Ici 0) :=
      h.continuous.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
        fun t h => ⟨h,mem_univ _⟩
    have he : Tendsto (fun t => u t v) (𝓝[>] 0) (𝓝 (u 0 v)) :=
      ((ht 0 (le_refl (0:ℝ))).mono Ioi_subset_Ici_self).tendsto
    have hx := (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).mono fun t ht =>
      (hs t ht).profile.pointwise_bounds (hs t ht).diff.continuous v
    exact ⟨ge_of_tendsto he (hx.mono fun _ hh => hh.1),le_of_tendsto he (hx.mono fun _ hh => hh.2)⟩
  exact ⟨h₀,ae_of_all _ fun v => (hb v).1,ae_of_all _ fun v => (hb v).2⟩

end FengWangKac.Sharp
