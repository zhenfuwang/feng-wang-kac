import FengWangKac.KacDiagonalTime
import FengWangKac.KacLocalLaw
import FengWangKac.InitialParticleFisher
import FengWangKac.KacBranchInputs
import FengWangKac.ParticleFisher

/-!
# The weighted particle H-theorem from Fisher information

The scalar variational bound may depend on N. It is used only to pass
to the limit in regularized identities at this fixed particle count.
No numerical Fisher constant enters the subsequent entropy rates.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {a : InitialBounds}
  {f : ℝ → Velocity → ℝ}

def UniformParticleFisher (F : ℝ → Configuration N → ℝ) : Prop :=
  ∃ I ≥ (0 : ℝ), ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ParticleFisherBound (F t) I

/-- Preservation of a variational bound suffices since the product
initial law has the prescribed Fisher information in each component. -/
theorem uniformParticleFisher_of_propagation (hf : InitialDensity a (f 0))
    (hi : F 0 = tensorDensity (f 0))
    (hp : ∀ I ≥ (0 : ℝ), ParticleFisherBound (F 0) I →
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ParticleFisherBound (F t) I) :
    UniformParticleFisher F :=
  ⟨√a.I₀,sqrt_nonneg _,hp _ (sqrt_nonneg _) (hi.symm ▸ hf.particleFisherBound)⟩

theorem UniformParticleFisher.score (h : UniformParticleFisher F) (hF : IsWeakKacSolution F) :
    ∃ B > (0 : ℝ), ∃ A : ℝ → Configuration N → Configuration N,
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasWeakScore (F t) (A t) ∧
        ∀ i, Integrable (fun V => ‖A t V i‖ ^ 2 * F t V) ∧
          (∫ V, ‖A t V i‖ ^ 2 * F t V) ≤ B := by
  obtain ⟨I,hI,hb⟩ := h
  choose! A ha using fun t (ht : 0 < t) (hx : ParticleFisherBound (F t) I) =>
    hx.exists_weakScore hI (hF.integrable ht.le) (hF.nonneg t ht.le)
  refine ⟨I^2+1,by positivity,A,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hb] with t ht hx
  obtain ⟨hs,hi⟩ := ha t ht hx
  exact ⟨hs,fun i => ⟨(hi i).1,(hi i).2.trans (le_add_of_nonneg_right zero_le_one)⟩⟩

theorem UniformParticleFisher.weighted (h : UniformParticleFisher F) (hN : 0 < N)
    (hF : IsWeakKacSolution F) {C c D d : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (he : ∀ t, 0 ≤ t → ∀ᵐ V ∂volume,
      d * exp (-D * energy V) ≤ F t V ∧ F t V ≤ C * exp (-c * energy V))
    (hf : ∀ t, 0 ≤ t → Integrable (fun V => F t V * log (F t V))) :
    ∃ A : ℝ → Configuration N → Configuration N,
      (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasWeakScore (F s) (A s) ∧
        Integrable (dissipationDensity (F s) (A s))) ∧ WeightedKacEntropyLaw F A := by
  obtain ⟨B,hB,A,hA⟩ := h.score hF
  have hl := hF.local_entropy_law hC hc hD hd hB he hA
  obtain ⟨hfin,hp⟩ := hl.compact hN hF hC hc hD hd he hf
  have hi := integrable_dissipation_of_compact_weights (fun s hs => hF.nonneg s hs.le)
    hN hf hfin hp
  exact ⟨A,(hA.and hi).mono fun _ hs => ⟨hs.1.1,hs.2⟩,.of_compact hF hN hf hi hp⟩

/-- The full entropy law and all score requirements are consequences. -/
theorem UniformParticleFisher.entropy_inputs (h : UniformParticleFisher F) (hN : 0 < N)
    (hF : IsWeakKacSolution F) (hw : WeakKacWellPosed N) (hf : InitialDensity a (f 0))
    (hi : F 0 = tensorDensity (f 0)) : ∃ A, ParticleEntropyInputs f F A := by
  obtain ⟨C,hC,c,hc,D,hD,d,hd,he⟩ := hF.gaussian_envelope hw hf hi
  obtain ⟨A,hA,hl⟩ := h.weighted hN hF hC hc hD hd he (hF.integrable_mul_log hw hf hi)
  exact ⟨A,hi,hF,hw.unique hF,hA,hl⟩

end FengWangKac
