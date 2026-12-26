import FengWangKac.ParticleEnvelopeBounds

/-!
# Strictly ordered radial envelopes for product data

The bounds here precede any construction of the weak evolution. Increasing
the lower Gaussian decay exponent and reducing its prefactor makes the
two radial functions strictly ordered on the entire nonnegative half-line.
Their difference is therefore an admissible positive weight. All estimates
also hold for the empty product.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ}

/-- The constants are uniform over all densities satisfying the given
initial bounds. The energy variable ranges over the full half-line. -/
theorem radial_sandwich_bounds (a : InitialBounds) (N : ℕ) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ),
      (∀ x, 0 ≤ x → d * exp (-D * x) < C * exp (-c * x)) ∧
      ∀ f : Velocity → ℝ, InitialDensity a f → ∀ V : Configuration N,
        d * exp (-D * energy V) ≤ tensorDensity f V ∧
        tensorDensity f V ≤ C * exp (-c * energy V) := by
  let c := a.L₀⁻¹
  let C := a.L₀ ^ N * exp (c * N)
  let E := 2 * a.L₁
  let b := exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁) ^ N * exp (E * N)
  let D := E + c
  let d := min (C / 2) b
  have hc : 0 < c := inv_pos.mpr a.gaussian_pos
  have hC : 0 < C := mul_pos (pow_pos a.gaussian_pos _) (exp_pos _)
  have hE : 0 < E := mul_pos zero_lt_two a.gradient_pos
  have hb : 0 < b := mul_pos (pow_pos (exp_pos _) _) (exp_pos _)
  have hD : 0 < D := add_pos hE hc
  have hd : 0 < d := lt_min (half_pos hC) hb
  have hdC : d < C := (min_le_left _ _).trans_lt (half_lt_self hC)
  have hdec (x : ℝ) (hx : 0 ≤ x) (u : ℝ) (hu : u ≤ D) :
      exp (-D * x) ≤ exp (-u * x) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) hx)
  refine ⟨C,hC,c,hc,D,hD,d,hd,?_,?_⟩
  · intro x hx
    exact (mul_lt_mul_of_pos_right hdC (exp_pos _)).trans_le
      (mul_le_mul_of_nonneg_left (hdec x hx c (le_add_of_nonneg_left hE.le)) hC.le)
  intro f hf V
  have hv : 0 ≤ energy V := (Nat.cast_nonneg N).trans (energy_ge_count V)
  constructor
  · refine (mul_le_mul (show d ≤ b from min_le_right _ _)
      (hdec _ hv E (le_add_of_nonneg_right hc.le)) (exp_pos _).le hb.le).trans ?_
    unfold b
    rw [← tensor_gaussian]
    exact Finset.prod_le_prod (fun i _ => mul_nonneg (exp_pos _).le (exp_pos _).le)
      (fun i _ => hf.gaussian_lower (V i))
  · unfold C
    rw [← tensor_gaussian]
    refine Finset.prod_le_prod (fun i _ => (hf.pos (V i)).le) (fun i _ => ?_)
    dsimp only [c]
    rw [neg_mul, ← div_eq_inv_mul, ← neg_div]
    exact hf.gaussian _

/-- Two strictly ordered radial comparators for the given product law. -/
theorem InitialDensity.radial_sandwich (hf : InitialDensity a f) (N : ℕ) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ),
      (∀ x, 0 ≤ x → d * exp (-D * x) < C * exp (-c * x)) ∧
      ∀ V : Configuration N, d * exp (-D * FengWangKac.energy V) ≤ tensorDensity f V ∧
        tensorDensity f V ≤ C * exp (-c * FengWangKac.energy V) := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,ho,h⟩ := radial_sandwich_bounds a N
  exact ⟨C,hC,c,hc,D,hD,d,hd,ho,h f hf⟩

/-- Both comparison functions are integrable with respect to configuration
volume. No well-posedness or positive particle count is required. -/
theorem InitialDensity.integrable_radial_sandwich (hf : InitialDensity a f) (N : ℕ) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ),
      (∀ x, 0 ≤ x → d * exp (-D * x) < C * exp (-c * x)) ∧
      (∀ V : Configuration N, d * exp (-D * FengWangKac.energy V) ≤ tensorDensity f V ∧
        tensorDensity f V ≤ C * exp (-c * FengWangKac.energy V)) ∧
      Integrable (fun V : Configuration N => d * exp (-D * FengWangKac.energy V)) ∧
      Integrable (fun V : Configuration N => C * exp (-c * FengWangKac.energy V)) := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,ho,h⟩ := hf.radial_sandwich N
  exact ⟨C,hC,c,hc,D,hD,d,hd,ho,h,
    Integrable.of_integral_ne_zero (particle_gaussian_mass_pos hd hD).ne',
    Integrable.of_integral_ne_zero (particle_gaussian_mass_pos hC hc).ne'⟩

end FengWangKac
