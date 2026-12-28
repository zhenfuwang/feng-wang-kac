import FengWangKac.SharpSmooth

/-! # Power estimates with second derivatives only at positive times -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

/-- The initial score needs only a linear bound and continuity.
Second derivatives enter the evolution strictly after time zero. -/
structure PowerData (l L G H : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  lower : 0 < l
  upper : 0 < L
  profile : ∀ t, 0 ≤ t → GaussianProfile l L (u t)
  initial : ContDiff ℝ 1 (u 0)
  score : ∃ J ≥ (0:ℝ), ∀ v, ‖logGradient (u 0) v‖ ≤ J * bracket v
  slice : ∀ t, 0 < t → Slice l L G H (u t)
  equation : ∀ t, 0 < t → LandauFluxEquationAt u t

variable {l G H h : ℝ}

theorem Reference.powerData (d : Reference l L G H u) : PowerData l L G H u := by
  have hb := d.flux 0 le_rfl
  refine ⟨d.lower,d.upper,d.profile,?_,⟨G,hb.gradient_nonneg,hb.gradient⟩,d.slice,d.equation⟩
  exact density_contDiff (d.diff 0 le_rfl) (d.profile 0 le_rfl).pos hb

namespace PowerData

variable (d : PowerData l L G H u)
include d

theorem diff (t : ℝ) (ht : 0 ≤ t) : Differentiable ℝ (u t) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact d.initial.differentiable le_rfl
  exact (d.slice t ht).diff

theorem flux (t : ℝ) (ht : 0 < t) : FluxBounds (u t) G H :=
  (d.slice t ht).flux

theorem smoothed (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) (ht : 0 < t) :
    Slice (lowerScale l L) (upperScale l L) (2 * G) (curvatureScale G H) (smooth h (u t)) :=
  (d.slice t ht).averaged hh hh'

theorem equations (hh : 0 < h) (hh' : h ≤ 1) (t : ℝ) (ht : 0 < t) :
    SmoothedEquations u h t (comparisonScale l L G H) (2 * linearScale l L G H) :=
  ⟨smooth_equation d.slice d.equation hh hh' ht,
    smooth_log_time d.slice d.equation hh hh' ht,
    (d.slice t ht).scalar_error_divergence hh hh',
    (d.slice t ht).uniform_errors hh hh',
    (d.slice t ht).centered hh hh'⟩

end PowerData

end FengWangKac.Sharp
