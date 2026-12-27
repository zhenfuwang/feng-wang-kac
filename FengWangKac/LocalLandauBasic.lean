import FengWangKac.LandauFluxEquivalence
import FengWangKac.CurvatureDerivative
import FengWangKac.LandauEntropy

/-!
# Classical Landau solutions with estimates on finite intervals

The Gaussian envelopes and logarithmic derivative bounds may depend on
the horizon. In particular no uniform large-time decay or regularity
estimate is used to derive the physical flux equation.
-/

noncomputable section
open MeasureTheory Real Set Metric
open scoped ContDiff

namespace FengWangKac

/-- The default initial condition is the classical data from the original
paper. Local flux and invariant identities use only the positive-time
estimates and continuity at zero, so a different initial predicate can
be retained when applying these identities to weakly differentiable data. -/
structure LocalLandauInputs (a : InitialBounds) (u : ℝ → Velocity → ℝ)
    (D : Prop := InitialDensity a (u 0)) : Prop where
  initial : D
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  profile : ∀ T, 0 < T → ∃ l > (0 : ℝ), ∃ L > (0 : ℝ), ∃ G H : ℝ,
    (∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (u t)) ∧
      ∀ t, 0 < t → t ≤ T → FluxBounds (u t) G H

namespace LocalLandauInputs

variable {D : Prop} {u : ℝ → Velocity → ℝ} {a : InitialBounds}

theorem space (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ (1 + 1) (u t) := h.classical.choose_spec.space t ht

theorem continuous (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 ≤ t) : Continuous (u t) := by
  exact h.classical.choose_spec.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,Set.mem_univ _⟩)

theorem time_continuous (h : LocalLandauInputs a u D) (v : Velocity) :
    ContinuousOn (fun t => u t v) (Ici 0) :=
  h.classical.choose_spec.continuous.comp
    (continuous_id.prodMk (continuous_const (y := v))).continuousOn
    fun _ ht => ⟨ht, mem_univ _⟩

theorem positiveDensity (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 ≤ t) :
    PositiveDensity (u t) := by
  obtain ⟨_,_,_,_,_,_,hp,_⟩ := h.profile (t+1) (by linarith)
  exact (hp t ht (by linarith)).toPositiveDensity

theorem pos (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 ≤ t) (v : Velocity) :
    0 < u t v := (h.positiveDensity t ht).pos v

theorem mass (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 ≤ t) :
    (∫ v, u t v) = 1 := (h.positiveDensity t ht).mass

/-- On the open interval from zero to twice the observation time there
is a common set of constants for all the spatial bounds. -/
theorem nearby (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 < t) :
    ∃ l > (0 : ℝ), ∃ L > (0 : ℝ), ∃ G H : ℝ, ∀ s ∈ ball t t,
      GaussianProfile l L (u s) ∧ FluxBounds (u s) G H ∧ Differentiable ℝ (u s) := by
  obtain ⟨l,hl,L,hL,G,H,hp,hb⟩ := h.profile (2*t) (by positivity)
  refine ⟨l,hl,L,hL,G,H,fun s hs => ?_⟩
  rw [mem_ball, Real.dist_eq, abs_lt] at hs
  have hs₀ : 0 < s := by linarith
  have hs₁ : s ≤ 2*t := by linarith
  exact ⟨hp s hs₀.le hs₁, hb s hs₀ hs₁, (h.space s hs₀).differentiable (by simp)⟩

theorem divergence (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 < t) :
    LandauFluxEquationAt u t := by
  obtain ⟨l,hl,L,hL,_,H,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self ht)
  have hc : LogCurvature (u t) H := ⟨hf.hessian_nonneg, hf.diff, hf.hessian⟩
  obtain ⟨_,_,hw,_,hB,hD⟩ := hc.gaussian_derivative (hp.fluxWeight hl hL) hd hp.pos
  exact h.classical.choose_spec.flux_equation_at ht hp.pos hc hw hB hD

end LocalLandauInputs
end FengWangKac
