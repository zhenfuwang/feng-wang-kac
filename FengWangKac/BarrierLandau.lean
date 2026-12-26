import FengWangKac.BarrierGaussian

/-!
# The Landau equation and the two Gaussian barriers of Section 2.1

We write the convolved Coulomb matrix as `σ σᵀ` via equality of quadratic
forms. The nondivergence equation then contains a sum of spatial second
derivatives in the frozen columns of `σ` and the reaction term `8π f²`.
We use only the upper and radial lower coefficient estimates of Lemma 2.1.
-/

noncomputable section

open MeasureTheory Set Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac

/-- Quadratic form of the Coulomb coefficient after convolution. -/
def landauQuadratic (g : Velocity → ℝ) (v p : Velocity) : ℝ :=
  ∫ w, ⟪p, coulomb (v - w) p⟫_ℝ * g w

/-- Classical nondivergence form of the spatially homogeneous
Landau–Coulomb equation, with the regularity needed for comparison. -/
structure IsClassicalLandauSolution (f : ℝ → Velocity → ℝ)
    (σ : ℝ → Velocity → DiffusionFrame) : Prop where
  nonneg : ∀ t : ℝ, 0 ≤ t → ∀ v, 0 ≤ f t v
  continuous : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ)
  space : ∀ t : ℝ, 0 < t → ContDiff ℝ (1 + 1) (f t)
  time : ∀ t : ℝ, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => f s v) t
  coeff_integrable : ∀ t : ℝ, 0 < t → ∀ v p : Velocity,
    Integrable (fun w => ⟪p, coulomb (v - w) p⟫_ℝ * f t w)
  factor : ∀ t : ℝ, 0 < t → ∀ v p,
    frameQuadratic (σ t v) p = landauQuadratic (f t) v p
  equation : ∀ t : ℝ, 0 < t → ∀ v,
    deriv (fun s => f s v) t = frameLaplacian (σ t v) (f t) v + 8 * π * f t v ^ 2

/-- The two parts of the coefficient estimates used for propagation.
Only the radial direction of the anisotropic lower bound is needed. -/
structure LandauCoefficientBounds (f : ℝ → Velocity → ℝ) (C c : ℝ) : Prop where
  upper_pos : 0 < C
  lower_pos : 0 < c
  upper : ∀ t : ℝ, 0 < t → ∀ v p,
    landauQuadratic (f t) v p ≤ C / bracket v * ‖p‖ ^ 2
  radial : ∀ t : ℝ, 0 < t → ∀ v,
    c * ‖v‖ ^ 2 / bracket v ^ 3 ≤ landauQuadratic (f t) v v

theorem frameTrace_eq_sum_basis (σ : DiffusionFrame) :
    frameTrace σ = ∑ i : Fin 3, frameQuadratic σ (EuclideanSpace.single i 1) := by
  simp only [frameTrace, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    frameQuadratic, EuclideanSpace.inner_single_left, map_one, one_mul]
  exact Finset.sum_comm

namespace IsClassicalLandauSolution

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {C c d B b : ℝ}

theorem trace_le (h : IsClassicalLandauSolution f σ)
    (ha : ∀ t : ℝ, 0 < t → ∀ v p, landauQuadratic (f t) v p ≤ C / bracket v * ‖p‖ ^ 2)
    {t : ℝ} (ht : 0 < t) (v : Velocity) :
    frameTrace (σ t v) ≤ 3 * C / bracket v := by
  rw [frameTrace_eq_sum_basis]
  calc
    _ ≤ ∑ _ : Fin 3, C / bracket v := by
      apply Finset.sum_le_sum
      intro i _
      rw [h.factor t ht]
      simpa only [EuclideanSpace.norm_single, norm_one, one_pow, mul_one] using
        ha t ht v (EuclideanSpace.single i 1)
    _ = _ := by simp [mul_div_assoc]

theorem supersolution (h : IsClassicalLandauSolution f σ) (t : ℝ) (ht : 0 < t) (v : Velocity) :
    frameLaplacian (σ t v) (f t) v ≤ deriv (fun s => f s v) t := by
  rw [h.equation t ht v]
  exact le_add_of_nonneg_right (by positivity)

/-- First comparison. The extra unit in the decay coefficient makes
the barrier strict even when the trace bound is attained. -/
theorem finite_gaussian_lower (h : IsClassicalLandauSolution f σ)
    (hC : 0 < C)
    (ha : ∀ t : ℝ, 0 < t → ∀ v p, landauQuadratic (f t) v p ≤ C / bracket v * ‖p‖ ^ 2)
    (hd : 0 < d) (hB : 0 < B)
    (hinit : ∀ v, d * exp (-B * ‖v‖ ^ 2) ≤ f 0 v) :
    ∀ t : ℝ, 0 ≤ t → ∀ v, gaussianBarrier d B (2 * B * (3 * C) + 1) t v ≤ f t v := by
  refine gaussianBarrier_comparison σ hd hB (by positivity) h.continuous h.space h.time
    h.nonneg hinit h.supersolution ?_
  intro t ht v _
  have hb : 1 ≤ bracket v := by
    rw [bracket, Real.one_le_sqrt]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have htr := (h.trace_le ha ht v).trans (div_le_self (by positivity) hb)
  have hq : 0 ≤ frameQuadratic (σ t v) v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ 2 * B),
    mul_nonneg (by positivity : 0 ≤ 4 * B ^ 2) hq]

/-- For `‖v‖ ≥ 1` the radial lower bound controls the trace term. -/
theorem exterior_strict (h : IsClassicalLandauSolution f σ)
    (ha : LandauCoefficientBounds f C c) {t : ℝ} (ht : 0 < t)
    {v : Velocity} (hv : 1 ≤ ‖v‖) (hb : 0 < b) (hb' : 3 * C < b * c) :
    0 < 4 * b ^ 2 * frameQuadratic (σ t v) v - 2 * b * frameTrace (σ t v) := by
  have hbr := bracket_pos v
  have hrad := (div_le_iff₀ (pow_pos hbr 3)).mp (ha.radial t ht v)
  rw [← h.factor t ht v v] at hrad
  have hx : c ≤ 2 * frameQuadratic (σ t v) v * bracket v := by
    apply le_of_mul_le_mul_right _ (pow_pos hbr 2)
    have hsq : bracket v ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      rw [bracket_sq]
      nlinarith
    linarith only [hrad, mul_le_mul_of_nonneg_left hsq ha.lower_pos.le]
  have htr := (le_div_iff₀ hbr).mp (h.trace_le ha.upper ht v)
  have hlt : frameTrace (σ t v) < 2 * b * frameQuadratic (σ t v) v := by
    apply lt_of_mul_lt_mul_right _ hbr.le
    linarith only [htr, hb', mul_le_mul_of_nonneg_left hx hb.le]
  linarith only [mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * b)]

/-- Second comparison. A stationary Gaussian below the solution on the
unit ball cannot cross it outside that ball. -/
theorem stationary_gaussian_lower (h : IsClassicalLandauSolution f σ)
    (ha : LandauCoefficientBounds f C c) (hd : 0 < d) (hb : 0 < b)
    (hb' : 3 * C < b * c) (hinit : ∀ v, d * exp (-b * ‖v‖ ^ 2) ≤ f 0 v)
    (hball : ∀ t : ℝ, 0 ≤ t → ∀ v : Velocity, ‖v‖ ≤ 1 → d ≤ f t v) :
    ∀ t : ℝ, 0 ≤ t → ∀ v, d * exp (-b * ‖v‖ ^ 2) ≤ f t v := by
  suffices hfinal : ∀ t : ℝ, 0 ≤ t → ∀ v, gaussianBarrier d b 0 t v ≤ f t v by
    simpa only [gaussianBarrier, zero_mul, sub_zero] using hfinal
  refine gaussianBarrier_comparison σ hd hb le_rfl h.continuous h.space h.time
    h.nonneg hinit h.supersolution ?_
  intro t ht v hlt
  have hv : 1 ≤ ‖v‖ := by
    by_contra! hsmall
    have hle : gaussianBarrier d b 0 t v ≤ d := by
      rw [gaussianBarrier, zero_mul, sub_zero]
      exact mul_le_of_le_one_right hd.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (sq_nonneg _)))
    exact not_le.mpr hlt (hle.trans (hball t ht.le v hsmall.le))
  rw [neg_zero]
  exact h.exterior_strict ha ht hv hb hb'

end IsClassicalLandauSolution

end FengWangKac
