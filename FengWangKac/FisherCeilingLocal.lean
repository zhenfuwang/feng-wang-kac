import FengWangKac.FisherCeiling
import FengWangKac.FisherHardy
import FengWangKac.FisherCoefficient
import FengWangKac.LocalLandau
import FengWangKac.LandauDerivativeBernsteinBounds

/-!
# Density ceiling from Fisher information and a polynomial moment

The Gaussian profile supplies the local boundedness and integrability
needed in the calculation. Its constants never enter the final ceiling.
-/

noncomputable section
open MeasureTheory Real Set Metric
open scoped ContDiff

namespace FengWangKac

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {I c M t : ℝ}

namespace LocalLandauInputs

theorem local_gaussian_upper (h : LocalLandauInputs a u) : LocalGaussianUpper u := by
  intro T hT
  obtain ⟨l,hl,L,hL,_,_,hp,_⟩ := h.profile (T+1) (by linarith)
  refine ⟨L,hL,l,hl,?_⟩
  intro s hs v
  exact ((hp s hs.1 (hs.2.trans (le_add_of_nonneg_right zero_le_one))).pointwise_bounds
    (h.continuous s hs.1) v).2

theorem polynomial_integrable (h : LocalLandauInputs a u) (ht : 0 < t) (k : ℕ) :
    Integrable (fun w => bracket w ^ k * u t w) := by
  obtain ⟨A,_,α,hα,hg⟩ := h.local_gaussian_upper t ht.le
  exact MomentGrowth.integrable_of_upper k (h.continuous t ht.le)
    (fun v => (h.pos t ht.le v).le) hα (hg t ⟨ht.le,le_rfl⟩)

theorem fisher_integrable (h : LocalLandauInputs a u) (ht : 0 < t) :
    Integrable (fun w => ‖logGradient (u t) w‖ ^ 2 * u t w) := by
  obtain ⟨_,_,_,_,G,_,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self ht)
  refine ((h.polynomial_integrable ht 2).const_mul (G^2)).mono'
    ((hf.diff.continuous.norm.pow 2).mul hd.continuous).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp.pos _).le), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf.gradient w) _)
    (hp.pos w).le

theorem hardy (h : LocalLandauInputs a u) (ht : 0 < t)
    (hb : (∫ w, ‖logGradient (u t) w‖ ^ 2 * u t w) ≤ I) (y : Velocity) :
    Integrable (fun w => (‖w-y‖ ^ 2)⁻¹ * u t w) ∧ (∫ w, (‖w-y‖ ^ 2)⁻¹ * u t w) ≤ I :=
  fisher_hardy ((h.space t ht).differentiable (by simp)) (h.pos t ht.le)
    (h.positiveDensity t ht.le).integrable (h.fisher_integrable ht) hb y

theorem fisher_coefficients (h : LocalLandauInputs a u) (ht : 0 < t)
    (hb : (∫ w, ‖logGradient (u t) w‖ ^ 2 * u t w) ≤ I)
    (hl : ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (u t) v p) :
    Moment.Coefficients (u t) (FisherCoefficient.upper I) c := by
  obtain ⟨l,h₁,L,h₂,_,_,hg⟩ := h.nearby t ht
  have hp := (hg t (mem_ball_self ht)).1
  have hx (p : Velocity) := FisherCoefficient.estimates (fun w => (hp.pos w).le) hp.mass
    (h.hardy ht hb) p (fun v => (hp.fluxWeight h₁ h₂).landau_hasFDerivAt v p)
  exact ⟨fun p => (hx p).1, hl, fun v p => ((hx p).2 v).1, fun v p => ((hx p).2 v).2⟩

end LocalLandauInputs

theorem fisher_density_bound_of_local (a : InitialBounds) (hc : 0 < c)
    (hM : 0 < M) (hI : 0 < I) :
    ∃ P > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 < t → ∀ v p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ landauQuadratic (u t) v p) →
      (∀ t, 0 < t → (∫ v, ‖logGradient (u t) v‖ ^ 2 * u t v) ≤ I) →
      ∀ {k : ℕ}, 13 ≤ k → (∀ t, 0 < t → (∫ w, bracket w ^ k * u t w) ≤ M) →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ P := by
  obtain ⟨P,hP,hb⟩ := fisher_density_bound a (FisherCoefficient.upper_pos I) hc hM hI
  refine ⟨P,hP,?_⟩
  intro u h hh hl hi k hk hm
  exact hb u _ h.initial h.classical.choose_spec h.smooth hh h.local_gaussian_upper
    (fun t ht => h.fisher_coefficients ht (hi t ht) (hl t ht)) hk
    (fun t ht => ⟨h.polynomial_integrable ht k,hm t ht⟩)
    (fun t ht => h.hardy ht (hi t ht))

end FengWangKac
