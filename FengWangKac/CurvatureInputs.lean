import FengWangKac.CompactMass
import FengWangKac.LandauFluxEquivalence
import FengWangKac.CurvatureDerivative
import FengWangKac.HessianFloor
import FengWangKac.BernsteinPropagation
import FengWangKac.ClassicalEstimates

/-!
# Removing the uniform score estimate from the classical inputs

We first conserve mass using compact velocity tests. A local Taylor
estimate gives a uniform positive floor on the unit ball. Exterior
comparison propagates this floor, and Section 2.2 then gives the
gradient bound. No step in this argument assumes a bound on the
positive-time gradient.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure CurvatureBounds where
  A : ℝ
  α : ℝ
  H : ℝ
  A_pos : 0 < A
  α_pos : 0 < α
  H_nonneg : 0 ≤ H

structure CurvatureInputs (a : InitialBounds) (b : CurvatureBounds)
    (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  upper : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ b.A * exp (-b.α * ‖v‖ ^ 2)
  hessian : ∀ t, 0 < t → ∀ v, ‖logHessian (u t) v‖ ≤ b.H * bracket v ^ 2

namespace CurvatureInputs

variable {u : ℝ → Velocity → ℝ} {a : InitialBounds} {b : CurvatureBounds}

theorem pos (h : CurvatureInputs a b u) (t : ℝ) (ht : 0 ≤ t) (v : Velocity) :
    0 < u t v :=
  h.classical.choose_spec.positive h.initial b.A_pos b.α_pos h.upper t ht v

theorem continuous (h : CurvatureInputs a b u) (t : ℝ) (ht : 0 ≤ t) : Continuous (u t) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h.initial.continuous
  · exact (h.classical.choose_spec.space t ht).continuous

theorem log_diff (h : CurvatureInputs a b u) (t : ℝ) (ht : 0 ≤ t) :
    Differentiable ℝ (logDensity (u t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h.initial.log_diff
  · exact ((h.classical.choose_spec.space t ht).differentiable (by simp)).log
      fun v => (h.pos t ht.le v).ne'

theorem curvature (h : CurvatureInputs a b u) (t : ℝ) (ht : 0 < t) :
    LogCurvature (u t) b.H :=
  ⟨b.H_nonneg, (contDiff_logGradient (h.pos t ht.le)
    (h.classical.choose_spec.space t ht)).differentiable le_rfl, h.hessian t ht⟩

theorem all_times (h : CurvatureInputs a b u) (t : ℝ) (ht : 0 ≤ t) :
    LogCurvature (u t) (max a.L₂ b.H) := by
  have hh := a.hessian_pos.le.trans (le_max_left a.L₂ b.H)
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨hh,h.initial.gradient_diff,fun v => (h.initial.hessian_bound v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  · exact ⟨hh,(h.curvature t ht).diff,fun v => (h.hessian t ht v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

theorem gradient_continuous (h : CurvatureInputs a b u) :
    ContinuousOn (fun z : ℝ × Velocity => logGradient (u z.1) z.2) (Ici 0 ×ˢ univ) :=
  continuousOn_logGradient_of_hessian h.pos h.classical.choose_spec.continuous h.log_diff
    (fun t ht => (h.all_times t ht).diff) (fun t ht => (h.all_times t ht).bound)

theorem flux_weight (h : CurvatureInputs a b u) (t : ℝ) (ht : 0 < t) :
    FluxWeight (u t) (b.A * exp (b.α / 3) / (b.α / 3)) (2 * (b.α / 3)) := by
  refine FluxWeight.of_gaussian (h.continuous t ht.le).aestronglyMeasurable b.A_pos.le
    (div_pos b.α_pos (by norm_num)) ?_
  filter_upwards [h.upper t ht.le] with v hv
  rwa [Real.norm_of_nonneg (h.pos t ht.le v).le, show 3 * (b.α / 3) = b.α by ring]

/-- The divergence form follows from the classical equation. The
Coulomb trace calculation includes the singular term at coincidence. -/
theorem divergence (h : CurvatureInputs a b u) (t : ℝ) (ht : 0 < t) :
    LandauFluxEquationAt u t := by
  have hs := h.classical.choose_spec
  have hd := (hs.space t ht).differentiable (by simp)
  have hp := h.pos t ht.le
  obtain ⟨_,_,hw,_,hB,hb⟩ := (h.curvature t ht).gaussian_derivative (h.flux_weight t ht) hd hp
  exact hs.flux_equation_at ht hp (h.curvature t ht) hw hB hb

/-- This proof uses the difference of scores in the flux, before
applying any bound on the score itself. -/
theorem mass (h : CurvatureInputs a b u) : ∀ t, 0 ≤ t → (∫ v, u t v) = 1 := by
  let K := b.A * exp (b.α / 3) / (b.α / 3)
  let r := 2 * (b.α / 3)
  have ha : 0 < b.α / 3 := div_pos b.α_pos (by norm_num)
  have hr : 0 < r := mul_pos zero_lt_two ha
  have hw (t : ℝ) (ht : 0 < t) : FluxWeight (u t) K r := h.flux_weight t ht
  have hx (t : ℝ) (ht : 0 < t) := (h.curvature t ht).mass_contDiff (hw t ht) (h.pos t ht.le)
    (h.classical.choose_spec.space t ht)
  apply mass_of_integrable_flux h.classical.choose_spec h.smooth b.A_pos b.α_pos h.upper
    h.initial.mass h.divergence hx
  intro T _
  let B := fun v : Velocity => LogCurvature.boundScale b.H K r * exp (-r * ‖v‖ ^ 2)
  have hi : Integrable B := (gaussian_integrable_velocity hr).const_mul _
  refine ⟨∫ v, B v, fun t ht => ?_⟩
  have hb := (h.curvature t ht.1).mass_flux_bound (hw t ht.1)
  have hi' := hi.mono' (hx t ht.1).continuous.aestronglyMeasurable hb
  exact ⟨hi', integral_mono_ae hi'.norm hi hb⟩

theorem profiles (a : InitialBounds) (b : CurvatureBounds) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∀ u, CurvatureInputs a b u →
      ∀ t, 0 ≤ t → GaussianProfile l U (u t) := by
  have hH := a.hessian_pos.trans_le (le_max_left a.L₂ b.H)
  obtain ⟨d,hd,hball⟩ := unitBall_floor_of_log_hessian b.A_pos b.α_pos hH
  obtain ⟨C,hC,c,hc,hcoeff⟩ := landau_coefficients_of_gaussian b.A_pos b.α_pos
  let D := min d (exp (-log maxwellianScale - 3 / 2 - 8 * a.L₁))
  let B := 2 * a.L₁ + 3 * C / c
  have hD : 0 < D := lt_min hd (exp_pos _)
  have hstart : 2 * a.L₁ < B := lt_add_of_pos_right _ (by positivity)
  have hB : 0 < B := (mul_pos zero_lt_two a.gradient_pos).trans hstart
  have hbc : 3 * C < B * c := by
    unfold B
    rw [add_mul, div_mul_cancel₀ _ hc.ne']
    exact lt_add_of_pos_left _ (mul_pos (mul_pos zero_lt_two a.gradient_pos) hc)
  refine ⟨min D b.α, lt_min hD b.α_pos, max B b.A, hB.trans_le (le_max_left _ _), ?_⟩
  intro u h
  obtain ⟨σ, hσ⟩ := h.classical
  have hl : ∀ t, 0 ≤ t → ∀ v, D * exp (-B * ‖v‖ ^ 2) ≤ u t v := by
    apply hσ.stationary_gaussian_lower (hcoeff u σ hσ h.mass h.upper) hD hB hbc
    · intro v
      exact le_trans (mul_le_mul (min_le_right _ _) (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hstart.le) (sq_nonneg _))) (exp_pos _).le
        (exp_pos _).le) (h.initial.gaussian_lower v)
    · intro t ht v hv
      have hk := h.all_times t ht
      exact (min_le_left _ _).trans (hball _ (h.pos t ht) (h.mass t ht) (h.upper t ht)
        (h.log_diff t ht) hk.diff hk.bound v hv)
  intro t ht
  refine ⟨⟨h.pos t ht,h.mass t ht⟩, ?_, ?_⟩
  · filter_upwards with v
    exact le_trans (mul_le_mul (min_le_left _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _)))
      (exp_pos _).le hD.le) (hl t ht v)
  · filter_upwards [h.upper t ht] with v hv
    exact hv.trans (mul_le_mul (le_max_right _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _)))
      (exp_pos _).le (b.A_pos.le.trans (le_max_right _ _)))

/-- A single choice of gradient constant works for all the flows with
the prescribed initial and curvature data. -/
theorem classical_inputs (a : InitialBounds) (b : CurvatureBounds) :
    ∃ G > (0 : ℝ), ∀ u, CurvatureInputs a b u →
      ClassicalInputs a ⟨b.A,b.α,G,b.H,b.A_pos,b.α_pos⟩ u := by
  obtain ⟨l,hl,L,hL,hp⟩ := profiles a b
  obtain ⟨G,hG,hgrad⟩ := log_gradient_of_gaussian a hl hL
  refine ⟨G,hG,fun u h => ⟨h.initial,h.classical,h.smooth,h.upper,?_,h.divergence⟩⟩
  intro t ht
  have hg := hgrad u _ h.initial h.classical.choose_spec h.smooth h.gradient_continuous
    (hp u h) t ht.le
  exact ⟨hG.le,b.H_nonneg,(h.curvature t ht).diff,hg,h.hessian t ht⟩

end CurvatureInputs
end FengWangKac
