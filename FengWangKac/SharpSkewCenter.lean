import FengWangKac.SharpSkewDual
import FengWangKac.LandauEntropyPair

/-!
# Centered scalar kernels for the skew cancellation

The first subtraction removes the conditional mean at fixed first
velocity. The second subtracts the remaining mean at fixed second
velocity. Both operations preserve polynomial growth in the latter.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace FengWangKac.Sharp.Skew

def row (μ : Measure Velocity) (t : Velocity × Velocity → ℝ) (z : Velocity × Velocity) :=
  t z - ∫ w, t (z.1,w) ∂μ

def center (μ : Measure Velocity) (t : Velocity × Velocity → ℝ) (z : Velocity × Velocity) :=
  row μ t z - ∫ v, row μ t (v,z.2) ∂μ

def transport (f : Velocity → ℝ) (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  ⟪φ z.1,collisionFlux f z.1 z.2⟫_ℝ

def remainder (f : Velocity → ℝ) (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  ⟪φ z.1,B f z.1 z.2 - divK z.1 z.2⟫_ℝ

def skew (φ : Velocity → Velocity) (a : Velocity) (z : Velocity × Velocity) :=
  ⟪φ z.1,K z.1 z.2 a⟫_ℝ

variable {μ : Measure Velocity} {t : Velocity × Velocity → ℝ}
  {φ : Velocity → Velocity} {f : Velocity → ℝ} {G H : ℝ}

theorem measurable_row (μ : Measure Velocity) [SFinite μ] (ht : Measurable t) :
    Measurable (row μ t) :=
  ht.sub ((ht.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.comp measurable_fst)

theorem measurable_center (μ : Measure Velocity) [SFinite μ] (ht : Measurable t) :
    Measurable (center μ t) :=
  (measurable_row μ ht).sub (((measurable_row μ ht).stronglyMeasurable.integral_prod_left'
    (μ := μ)).measurable.comp measurable_snd)

theorem measurable_transport (h : FluxBounds f G H) (hφ : Continuous φ) :
    Measurable (transport f φ) :=
  (show Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ) from
    continuous_fst.inner continuous_snd).measurable.comp
    ((hφ.measurable.comp measurable_fst).prodMk h.measurable_collisionFlux_pair)

theorem norm_transport (h : FluxBounds f G H) (φ : Velocity → Velocity) (v w : Velocity) :
    ‖transport f φ (v,w)‖ ≤ (3 * G + 5 * H) * ‖φ v‖ * bracket w ^ 2 :=
  (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (h.flux_right v w) (norm_nonneg _)).trans_eq (by ring))

theorem integrable_transport (h : FluxBounds f G H) (hφ : Continuous φ)
    (h₂ : Integrable (fun w => bracket w ^ 2) μ) (v : Velocity) :
    Integrable (fun w => transport f φ (v,w)) μ :=
  (h₂.const_mul ((3 * G + 5 * H) * ‖φ v‖)).mono'
    (((measurable_transport h hφ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (ae_of_all _ fun w => norm_transport h φ v w)

theorem norm_row (h : FluxBounds f G H)
    (h₂ : Integrable (fun w => bracket w ^ 2) μ) (φ : Velocity → Velocity) (v w : Velocity) :
    ‖row μ (transport f φ) (v,w)‖ ≤ (3 * G + 5 * H) * ‖φ v‖ *
      (bracket w ^ 2 + ∫ y, bracket y ^ 2 ∂μ) := by
  rw [row,mul_add]
  refine (norm_sub_le _ _).trans (add_le_add (norm_transport h _ _ _) ?_)
  simpa only [integral_const_mul] using norm_integral_le_of_norm_le
    (h₂.const_mul ((3 * G + 5 * H) * ‖φ v‖)) (ae_of_all μ (norm_transport h φ v))

theorem integrable_column [SFinite μ] (h : FluxBounds f G H) (hφ : Continuous φ)
    (h₂ : Integrable (fun w => bracket w ^ 2) μ)
    (h₁ : Integrable (fun v => ‖φ v‖) μ) (w : Velocity) :
    Integrable (fun v => row μ (transport f φ) (v,w)) μ :=
  ((h₁.const_mul (3 * G + 5 * H)).mul_const
    (bracket w ^ 2 + ∫ y, bracket y ^ 2 ∂μ)).mono'
      (((measurable_row μ (measurable_transport h hφ)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun v => norm_row h h₂ φ v w)

theorem norm_center (h : FluxBounds f G H)
    (h₂ : Integrable (fun w => bracket w ^ 2) μ)
    (h₁ : Integrable (fun v => ‖φ v‖) μ) (v w : Velocity) :
    ‖center μ (transport f φ) (v,w)‖ ≤
      (3 * G + 5 * H) * (‖φ v‖ + ∫ x, ‖φ x‖ ∂μ) * (bracket w ^ 2 + ∫ y, bracket y ^ 2 ∂μ) := by
  rw [center,mul_add (3 * G + 5 * H),add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (norm_row h h₂ φ v w) ?_)
  simpa only [integral_mul_const,integral_const_mul] using norm_integral_le_of_norm_le
    ((h₁.const_mul (3 * G + 5 * H)).mul_const (bracket w ^ 2 + ∫ y, bracket y ^ 2 ∂μ))
    (ae_of_all μ fun x => norm_row h h₂ φ x w)

end FengWangKac.Sharp.Skew
