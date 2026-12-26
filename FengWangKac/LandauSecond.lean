import FengWangKac.LandauSecondCancellation
import FengWangKac.LandauSecondTransfer

/-!
# Second spatial derivative of the Landau coefficient

Lemma 2.7 for k = 2. We require differentiability, positivity, a Gaussian
upper bound and a first logarithmic derivative bound. The second derivative
of the coefficient exists even without an estimate for the second
derivative of the density. Its cubic decay follows from integration by
parts against one and the global difference bound.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {K a B b : ℝ}

/-- A Gaussian derivative is integrable and has integral zero in every
constant direction. -/
theorem FluxWeight.integral_derivative_zero (h : FluxWeight f K a)
    (hd : Differentiable ℝ f) (q : Velocity)
    (hg : FluxWeight (fun w => fderiv ℝ f w q) B b) :
    (∫ w, fderiv ℝ f w q) = 0 := by
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := f) (v := q)
    (by simp) (by simpa using hg.integrable) (by simpa using h.integrable)
    (differentiable_const _) hd
  simpa using he

private theorem derivative_fluxWeight (ha : 0 < a) (hB : 0 ≤ B)
    (hb : ∀ w, ‖fderiv ℝ f w‖ ≤ B * exp (-a * ‖w‖ ^ 2)) (q : Velocity) :
    FluxWeight (fun w => fderiv ℝ f w q) (B * exp (a/3) / (a/3) * ‖q‖) (2 * (a/3)) := by
  rw [show B * exp (a/3) / (a/3) * ‖q‖ = B * ‖q‖ * exp (a/3) / (a/3) by ring]
  refine FluxWeight.of_gaussian
    ((measurable_fderiv ℝ f).aestronglyMeasurable.apply_continuousLinearMap q)
    (by positivity) (by positivity) ?_
  filter_upwards with w
  rw [show 3 * (a/3) = a by ring, mul_right_comm B]
  exact ((fderiv ℝ f w).le_opNorm q).trans (mul_le_mul_of_nonneg_right (hb w) (norm_nonneg _))

/-- Lemma 2.7 for the mixed second directional derivative of the quadratic
form in p. The constant is independent of f, v and all directions. -/
theorem landau_second_derivative {A α G : ℝ} (hA : 0 < A) (hα : 0 < α) (hG : 0 ≤ G) :
    ∃ C > (0 : ℝ), ∀ f : Velocity → ℝ, Differentiable ℝ f → (∀ v, 0 < f v) →
      (∀ᵐ v ∂volume, f v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      (∀ w, ‖logGradient f w‖ ≤ G * bracket w) →
      ∀ v p q, DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => landauQuadratic f y p) x q) v ∧
        ∀ r, |fderiv ℝ (fun x => fderiv ℝ (fun y => landauQuadratic f y p) x q) v r| ≤
          C / bracket v ^ 3 * ‖p‖ ^ 2 * ‖q‖ * ‖r‖ := by
  let a₀ := 2 * (α / 3)
  let K₀ := A * exp (α / 3) / (α / 3)
  let a := 2 * (a₀ / 3)
  let K := G * K₀ * exp (a₀ / 3) / (a₀ / 3)
  let b := 2 * (a / 3)
  let B := K * exp (a / 3) / (a / 3)
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  have ha : 0 < a := by unfold a; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hb : 0 < b := by unfold b; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hm := fluxEnvelopeMass_nonneg ha
  have hm' := fluxEnvelopeMass_nonneg hb
  let C := 80 * K * fluxEnvelopeMass a + 672 * B * fluxEnvelopeMass b
  refine ⟨C + 1, by unfold C; positivity, ?_⟩
  intro f hd hp hu hgrad v p q
  have h₀ : FluxWeight f K₀ a₀ := by
    refine FluxWeight.of_gaussian hd.continuous.aestronglyMeasurable hA.le (by positivity) ?_
    filter_upwards [hu] with w hw
    rwa [Real.norm_of_nonneg (hp w).le, show 3 * (α / 3) = α by ring]
  have hg := h₀.gaussian_derivative hd hp hG hgrad
  let g (w : Velocity) := fderiv ℝ f w q
  have h : FluxWeight g (K * ‖q‖) a :=
    derivative_fluxWeight ha₀ (mul_nonneg hG hK₀.le) hg q
  have h₂ : FluxWeight (fun w => g w * bracket w ^ 2) (B * ‖q‖) b := by
    convert h.with_second_moment using 1
    unfold B
    ring
  have he : (fun x => fderiv ℝ (fun y => landauQuadratic f y p) x q) =
      fun x => landauQuadratic g x p :=
    funext fun x => h₀.landau_derivative_transfer hd (mul_nonneg hG hK₀.le) hg x p q
  rw [he]
  refine ⟨(h.landau_hasFDerivAt v p).differentiableAt, ?_⟩
  intro r
  refine (h.landau_derivative_zero_mean h₂ (h₀.integral_derivative_zero hd q h) v p r).trans ?_
  calc
    _ = C / bracket v ^ 3 * ‖p‖ ^ 2 * ‖q‖ * ‖r‖ := by unfold C; ring
    _ ≤ _ := by
      have hv := bracket_pos v
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end FengWangKac
