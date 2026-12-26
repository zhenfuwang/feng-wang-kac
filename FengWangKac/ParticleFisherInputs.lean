import FengWangKac.ParticleFisher
import FengWangKac.ParticleDissipationLimit
import FengWangKac.KacBranchInputs

/-!
# Particle inputs with distributional Fisher information

A Riesz representative at each regular time supplies the score used in
the entropy argument. The production assumption only tests smooth compact
energy weights. It includes local integrability of the dissipation
since the Coulomb kernel is singular even on bounded energy sets.

Weak well-posedness for all probability densities is stronger than
uniqueness at the prescribed product datum. The comparison with stationary
Gaussian envelopes uses this additional hypothesis to prove finiteness of
the endpoint entropies.
-/

noncomputable section
open MeasureTheory Set

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {f : ℝ → Velocity → ℝ}

/-- The score is chosen separately at each time. The statement concerns
almost every time slice and imposes no joint measurability assumption. -/
theorem IsWeakKacSolution.exists_square_score (hF : IsWeakKacSolution F)
    (hf : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), FiniteParticleFisher (F t)) :
    ∃ A : ℝ → Configuration N → Configuration N,
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasWeakScore (F t) (A t) ∧
        ∀ i, Integrable (fun V => ‖A t V i‖ ^ 2 * F t V) := by
  choose! A hA using fun t (ht : 0 < t) (h : FiniteParticleFisher (F t)) =>
    h.exists_weakScore (hF.integrable ht.le) (hF.nonneg t ht.le)
  refine ⟨A, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hf] with t ht h
  exact hA t ht h

/-- The remaining assumptions on the particle evolution, stated without
selecting a representative of its logarithmic derivative. -/
structure ParticleFisherInputs (f : ℝ → Velocity → ℝ)
    (F : ℝ → Configuration N → ℝ) : Prop where
  initial : F 0 = tensorDensity (f 0)
  weak : IsWeakKacSolution F
  well_posed : WeakKacWellPosed N
  fisher : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), FiniteParticleFisher (F t)
  production : ∀ A : ℝ → Configuration N → Configuration N,
    (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasWeakScore (F t) (A t) ∧
      ∀ i, Integrable (fun V => ‖A t V i‖ ^ 2 * F t V)) →
    CompactKacDissipationFinite F A ∧ CompactKacEntropyProduction F A

/-- Select a square-integrable weak score and pass from compact to arbitrary
smooth energy multipliers taking values in the unit interval. -/
theorem ParticleFisherInputs.exists_entropy_inputs {a : InitialBounds}
    (h : ParticleFisherInputs f F) (hi : InitialDensity a (f 0)) (hn : 0 < N) :
    ∃ A, ParticleEntropyInputs f F A := by
  obtain ⟨A,hA⟩ := h.weak.exists_square_score h.fisher
  obtain ⟨hl,hp⟩ := h.production A hA
  have hd := integrable_dissipation_of_compact_weights (fun s hs => h.weak.nonneg s hs.le)
    hn (h.weak.integrable_mul_log h.well_posed hi h.initial) hl hp
  refine ⟨A,h.initial,h.weak,h.well_posed.unique h.weak,?_,
    WeightedKacEntropyLaw.of_compact_product h.weak hn h.well_posed hi h.initial hd hp⟩
  filter_upwards [hA,hd] with t ht ht'
  exact ⟨ht.1,ht'⟩

end FengWangKac
