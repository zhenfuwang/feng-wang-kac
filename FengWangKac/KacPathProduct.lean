import FengWangKac.KacPathForward
import FengWangKac.OriginalPropagation

/-!
# Particle processes with product initial law

The initial law is an equality of measures. The evolution gives a
family of densities with the correct almost-everywhere product datum.
This lets us apply all the estimates for weak solutions to the processes.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ}

theorem particlePDF.eq_of_law {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Configuration N}
    (ha : μ.map Y ≪ volume) {G : Configuration N → ℝ} (hi : Integrable G)
    (hn : ∀ᵐ V ∂volume, 0 ≤ G V) (hG : μ.map Y = ParticleFisher.law G) :
    particlePDF μ Y =ᵐ[volume] G := by
  have hp := particlePDF.integrable μ Y
  apply ae_eq_of_integral_contDiff_smul_eq hp.locallyIntegrable hi.locallyIntegrable
  intro φ _ _
  simp only [smul_eq_mul]
  rw [← ParticleFisher.integral_law hp (particlePDF.nonneg μ Y),
    ← ParticleFisher.integral_law hi hn,particlePDF.law ha,hG]

theorem process_product_evolution {f₀ : Velocity → ℝ} (hi : InitialDensity a f₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Configuration n}
    (hp : ∀ n, 0 < n → KacPathIdentity (μ n) (X n) KacDiffusion.generator)
    (ha : ∀ n, 0 < n → ∀ t, 0 ≤ t → (μ n).map (X n t) ≪ volume)
    (h₀ : ∀ n, 0 < n → (μ n).map (X n 0) = ParticleFisher.law (tensorDensity f₀)) :
    ProductEvolution (fun n t => particlePDF (μ n) (X n t)) f₀ := by
  intro n hn
  exact ⟨(hp n hn).forward (ha n hn),particlePDF.eq_of_law (ha n hn 0 le_rfl)
    (tensorDensity_integrable hi.integrable) (ae_of_all _ (tensorDensity_nonneg hi.nonneg))
    (h₀ n hn)⟩

end FengWangKac
