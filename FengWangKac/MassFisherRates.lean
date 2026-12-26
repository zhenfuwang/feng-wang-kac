import FengWangKac.MassFisherNorms
import FengWangKac.WeakParticleRates
import FengWangKac.FisherMonotonicity

/-!
# Main estimates for solutions with conserved mass and finite Fisher bounds

The results use the mass and Fisher properties in Section 1.1.
Only a finite Fisher bound on each finite time interval is needed.
The comparison on bounded cylinders recovers all local norm bounds,
including control near the initial time. The constants in the rates
depend solely on the five parameters of Assumption 1.2.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem LocallyBoundedFisher.of_bound {I : ℝ} (h : ∀ t, 0 < t →
    Integrable (fun v => ‖logGradient (f t) v‖ ^ 2 * f t v) ∧
    (∫ v, ‖logGradient (f t) v‖ ^ 2 * f t v) ≤ I) : LocallyBoundedFisher f :=
  fun _ _ => ⟨I, fun t ht _ => h t ht⟩

/-- In the smooth solution class with this datum, local norm control
is equivalent to the cited mass and Fisher estimates, including at zero. -/
theorem IsClassicalLandauSolution.local_norms_iff_mass_fisher
    (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ)) :
    LocallyBoundedLandau f ↔ (∀ t, 0 ≤ t → (∫ v, f t v) = 1) ∧
      ∀ t, 0 ≤ t → Integrable (fun v => ‖logGradient (f t) v‖ ^ 2 * f t v) ∧
        (∫ v, ‖logGradient (f t) v‖ ^ 2 * f t v) ≤ a.I₀ := by
  constructor
  · intro hb
    have hu := (h.upper_trace hi hs hb).local_inputs
    exact ⟨hu.mass,fun t ht => ⟨hu.fisher_integrable_nonneg_time t ht,hu.fisher_le_initial t ht⟩⟩
  · rintro ⟨hm,hF⟩
    exact h.local_norms_of_mass_fisher hi hs (fun t ht => hm t ht.le)
      (.of_bound (I := a.I₀) (fun t ht => hF t ht.le))

/-- Theorems 1.3 and 1.5 and Corollary 1.4, with no bound on the
density at positive times among the assumptions. -/
theorem weak_particle_rates_of_mass_fisher (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, f t v) = 1) → LocallyBoundedFisher f →
      IsWeakKacSolution (N := n) F →
      F 0 =ᵐ[volume] tensorDensity (f 0) → ParticleRates K D d f F := by
  obtain ⟨K,hK,D,hD,d,hd,hr⟩ := weak_particle_rates a
  refine ⟨K,hK,D,hD,d,hd,?_⟩
  intro n hn f σ F hi h hs hm hF
  exact hr hn f σ F hi h hs (h.local_norms_of_mass_fisher hi hs hm hF)

/-- Proposition 1.6 for the same class of continuum solutions. -/
theorem logarithmic_growth_of_mass_fisher (a : InitialBounds) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, u t v) = 1) → LocallyBoundedFisher u →
      ∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ u t v ∧
        u t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (u t) v‖ ≤ C * bracket v ∧
        ‖logHessian (u t) v‖ ≤ C * bracket v ^ 2 := by
  obtain ⟨c,hc,C,hC,hg⟩ := logarithmic_growth_of_local_norms a
  refine ⟨c,hc,C,hC,?_⟩
  intro u σ hi h hs hm hF
  exact hg u σ hi h hs (h.local_norms_of_mass_fisher hi hs hm hF)

end FengWangKac
