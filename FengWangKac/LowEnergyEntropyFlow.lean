import FengWangKac.LowEnergyEntropyScore
import FengWangKac.LowEnergyEntropyInterval
import FengWangKac.BoundedEntropyCore

/-!
# Entropy evolution of the localized particle flow

The constants in the collision form and in the time test come from the
normalized entropy. The spatial estimates below only justify integration
and the identification of the defect. No bound on that defect in terms
of entropy or dissipation is used here.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {b : LandauBounds}
  {f : ℝ → Velocity → ℝ} {F : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N}

theorem ParticleEntropyInputs.low_eq (h : ParticleEntropyInputs f F A) (L : ℝ) :
    lowEnergyLaw L F = (particleFlow L f F A).low L := by
  funext t
  rw [lowEnergyLaw,h.initial]
  rfl

theorem ParticleEntropyInputs.low_law (h : ParticleEntropyInputs f F A)
    (hn : 0 < N) (hf : ClassicalInputs a b f) (he : KacEnvelope F)
    (ha : ∀ t, 0 ≤ t → HasWeakScore (F t) (A t)) :
    IsWeakKacSolution (lowEnergyLaw a.L₀ F) ∧
    (∀ t, Function.support (lowEnergyLaw a.L₀ F t) ⊆ lowEnergy (energyThreshold a.L₀) N) ∧
    (∀ t, 0 ≤ t → EntropyPair (lowEnergyLaw a.L₀ F t) (tensorDensity (f t))) ∧
    LogTensorTestLaw (lowEnergyLaw a.L₀ F) f ∧
    RelativeEntropyIntervalLaw (lowEnergyLaw a.L₀ F) f (lowRelativeScore a.L₀ f A) := by
  have hlaw := (h.low_score hn hf ha).2
  rw [h.low_eq] at hlaw ⊢
  let s := particleFlow a.L₀ f F A
  let G := s.low a.L₀
  have raw := h.flow hn hf
  obtain ⟨l,hl,U,hU,hu⟩ := ClassicalInputs.profiles a b
  have hp := hu f hf
  have hc : s.Core a.L₀ l U :=
    ⟨raw.product_initial,hp,ae_of_all _ hf.initial.gaussian,raw.kac,raw.particles⟩
  have hL := a.gaussian_pos
  obtain ⟨hlo,_,hs,_⟩ := hc.branches hn hL
  obtain ⟨M,hM⟩ := LocalizedFlow.low_bounded hc hn hL he
  have hpair := hc.lowPair hn hL hl hU
  have hj : LogTensorTestLaw G f := weak_logarithmic_test hn hlo (fun t _ => hs t)
    hf.smooth hf.initial.continuous hf.time_continuous hl hU hp hf.flux hf.divergence
    raw.scores raw.absolute
  have hd : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      SpatialEntropyData (G t) (f t) (lowRelativeScore a.L₀ f A t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,raw.scores] with t ht ha'
    have ht' := le_of_lt (show 0 < t from ht)
    exact SpatialEntropyData.of_profile (hp t ht') hl hU (hf.space t ht) (hf.flux t ht)
      (hlo.integrable ht') (hlo.nonneg t ht') (hs t) ha'.1 ha'.2
  exact ⟨hlo,hs,hpair,hj,relative_entropy_interval_law hlo hs hf.pos hf.continuous
    (fun t ht => (hpair t ht).integrable) hlaw hj hd
    (fun _ _ hr ht => LowEnergyEntropy.defect_integrable hf hl hU hp hs hlo hM hj hd hr ht)⟩

end FengWangKac
