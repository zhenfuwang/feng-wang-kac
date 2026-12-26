import FengWangKac.KacWeightedEntropy
import FengWangKac.ClassicalEstimates

/-!
# Using particle data before localization

The input score and weighted entropy inequality refer to the original
solution. Both branches, the relative score and all entropy estimates
needed by the main proof are then constructed, including contraction
of the high-energy law at the stationary reference.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {f : ℝ → Velocity → ℝ} {F : ℝ → Configuration N → ℝ}
  {A : ℝ → Configuration N → Configuration N} {a : InitialBounds} {b : LandauBounds}

theorem energyCutoff_compact (hN : 0 < N) (L : ℝ) :
    HasCompactSupport (energyCutoff (N := N) (smoothCutoff L)) := by
  apply HasCompactSupport.of_support_subset_isCompact (lowEnergy_isCompact (energyThreshold L) N)
  intro V hv
  by_contra hn
  exact hv (energyCutoff_eq_zero hN (smoothCutoff_zero L) hn)

/-- All regularity and entropy conditions in this statement are on F. -/
structure ParticleEntropyInputs (f : ℝ → Velocity → ℝ) (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) : Prop where
  initial : F 0 = tensorDensity (f 0)
  weak : IsWeakKacSolution F
  unique : ∀ {G : ℝ → Configuration N → ℝ}, IsWeakKacSolution G →
    F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t
  score : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    HasWeakScore (F t) (A t) ∧ Integrable (dissipationDensity (F t) (A t))
  entropy : WeightedKacEntropyLaw F A

def particleFlow (L : ℝ) (f : ℝ → Velocity → ℝ) (F : ℝ → Configuration N → ℝ)
    (A : ℝ → Configuration N → Configuration N) : LocalizedFlow N :=
  ⟨f,F,fun t => shiftScore (f t) (localizedScore (energyCutoff (smoothCutoff L)) (A t))⟩

theorem ParticleEntropyInputs.flow (h : ParticleEntropyInputs f F A) (hN : 0 < N)
    (hf : ClassicalInputs a b f) : (particleFlow a.L₀ f F A).FlowInputs a b := by
  let L := a.L₀
  let ψ : ℝ → ℝ := fun x => smoothCutoff L (x / N)
  let χ := energyCutoff (N := N) (smoothCutoff L)
  let p := cutoffMass (N := N) (smoothCutoff L) (tensorDensity (f 0))
  have hψ : ContDiff ℝ ∞ ψ := (smoothCutoff_smooth L).comp (contDiff_id.div_const (N : ℝ))
  have hr (x : ℝ) (hx : 0 ≤ x) : ψ x ∈ Icc (0 : ℝ) 1 :=
    smoothCutoff_range L _ (div_nonneg hx (Nat.cast_nonneg _))
  have hb (V : Configuration N) : χ V ∈ Icc (0 : ℝ) 1 :=
    hr (energy V) ((Nat.cast_nonneg _).trans (energy_ge_count V))
  have hg := ae_of_all volume hf.initial.gaussian
  have hp : 0 < p := cutoffMass_pos_of_gaussian hN a.gaussian_pos
    hf.initial.nonneg hf.initial.mass hg
  have hq : 0 < 1-p := discardedMass_pos hN (tensorDensity_pos hf.initial.pos)
    (tensorDensity_mass_one hf.initial.mass) L
  obtain ⟨hlo,hhi,hs,_⟩ := h.weak.smooth_branches hN a.gaussian_pos h.initial
    hf.initial.pos hf.initial.mass hg
  refine ⟨hf,h.initial,h.weak,Or.inr ⟨fun _ ht =>
    h.weak.exchangeable_of_tensor h.unique h.initial ht,?_⟩,?_,?_⟩
  · have hd := KacEntropyDecay.of_hTheorem h.weak h.entropy.finite h.entropy.full
    have hh := h.entropy.localized h.weak (ψ := fun x => 1 - ψ x) (contDiff_const.sub hψ)
      (fun x hx => ⟨sub_nonneg.mpr (hr x hx).2, sub_le_self _ (hr x hx).1⟩) hq
    exact ⟨hd, hd.high_of_hTheorem h.weak hq hhi hh⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, h.score] with t ht ht'
    have ht₀ : 0 < t := ht
    have hl := ht'.1.localized (h.weak.integrable ht₀.le) (energyCutoff_smooth L)
      (energyCutoff_compact hN L) (fun V => (hb V).1) p
    refine ⟨hl.relative (hlo.integrable ht₀.le) (hs t)
      (contDiff_logGradient (hf.pos t ht₀.le) (hf.space t ht₀)).continuous, ?_⟩
    change Integrable (dissipationDensity (localizedDensity (ψ ∘ energy) (F t) p)
      (absoluteScore (f t) (shiftScore (f t) (localizedScore (ψ ∘ energy) (A t)))))
    rw [absolute_shiftScore]
    refine ((ht'.2.bdd_mul' (energyCutoff_smooth L).continuous.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun V => ?_)).div_const p).congr ?_
    · rw [Real.norm_of_nonneg (hb V).1]
      exact (hb V).2
    · exact ae_of_all _ fun V => (dissipationDensity_localized
        (hψ.differentiable (by simp)) _ _ _ V).symm
  · change AbsoluteEntropyLaw (fun t => localizedDensity χ (F t) p)
      (fun t => absoluteScore (f t) (shiftScore (f t) (localizedScore χ (A t))))
    simp only [absolute_shiftScore]
    exact (h.entropy.localized h.weak hψ hr hp).from_zero

end FengWangKac
