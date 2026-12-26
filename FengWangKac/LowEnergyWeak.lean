import FengWangKac.LowEnergyEntropy
import FengWangKac.RelativeScoreCongr

/-!
# Lemma 3.4 for every solution starting from the localized datum

The initial density is prescribed only up to a null set. A bounded
reference solution is available by localizing the solution from product
data. Uniqueness against this reference transfers the entropy law to any
weak solution with the localized initial density.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {L : ℝ} {g : Velocity → ℝ}
  {F G : ℝ → Configuration N → ℝ} {f : ℝ → Velocity → ℝ}
  {σ : ℝ → Velocity → DiffusionFrame}

/-- The initial low-energy probability density in Definition 3.1. -/
def lowEnergyProduct (L : ℝ) (g : Velocity → ℝ) {N : ℕ} : Configuration N → ℝ :=
  localizedDensity (energyCutoff (smoothCutoff L)) (tensorDensity g)
    (cutoffMass (N := N) (smoothCutoff L) (tensorDensity g))

theorem lowEnergyLaw_initial (L : ℝ) (h₀ : G 0 = tensorDensity g) :
    lowEnergyLaw L G 0 = lowEnergyProduct L g := by
  rw [lowEnergyLaw,h₀]
  rfl

theorem EnergyLocallyBounded.lowEnergyLaw (hb : EnergyLocallyBounded G)
    (hG : IsWeakKacSolution G) (hp : 0 < cutoffMass (smoothCutoff L) (G 0)) :
    EnergyLocallyBounded (lowEnergyLaw L G) := by
  intro R
  obtain ⟨B,hB,h⟩ := hb R
  refine ⟨B / cutoffMass (smoothCutoff L) (G 0),div_pos hB hp,fun t ht => ?_⟩
  filter_upwards [h t ht,hG.nonneg t ht] with V hV hv
  intro he
  have hχ : energyCutoff (smoothCutoff L) V ≤ 1 :=
    (smoothCutoff_range L _ (div_nonneg ((Nat.cast_nonneg N).trans (energy_ge_count V))
      (Nat.cast_nonneg N))).2
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left hv hχ).trans (hV he)) hp.le

/-- No bound is needed on the competing solution. -/
theorem IsWeakKacSolution.eq_lowEnergyLaw (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hi : InitialDensity a g) (h₀ : F 0 =ᵐ[volume] lowEnergyProduct a.L₀ g)
    (hG : IsWeakKacSolution G) (hg : G 0 = tensorDensity g) :
    ∀ t, 0 ≤ t → F t =ᵐ[volume] lowEnergyLaw a.L₀ G t := by
  have hp := cutoffMass_pos_of_gaussian hn a.gaussian_pos hi.nonneg hi.mass
    (ae_of_all _ hi.gaussian)
  have hb := (hG.product_envelope hn hi (Filter.EventuallyEq.of_eq hg)).energy_bounded
  have hL := hb.lowEnergyLaw (L := a.L₀) hG (by rw [hg]; exact hp)
  have hw : IsWeakKacSolution (lowEnergyLaw a.L₀ G) := by
    unfold lowEnergyLaw
    rw [hg]
    exact (hG.smooth_branches hn a.gaussian_pos hg hi.pos hi.mass (ae_of_all _ hi.gaussian)).1
  exact unique_of_reciprocal_contraction (fun _ h => h.reciprocal_contraction hn) hF hw hL
    (by rw [lowEnergyLaw_initial _ hg]; exact h₀)

theorem IsWeakKacSolution.unique_lowEnergyProduct (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hi : InitialDensity a g) (h₀ : F 0 =ᵐ[volume] lowEnergyProduct a.L₀ g) :
    UniqueWeakKacFrom F := by
  obtain ⟨W,hW,hw,_⟩ := hi.exists_unique_weak_kac hn
  intro D hD he t ht
  exact (hF.eq_lowEnergyLaw hn hi h₀ hW hw t ht).trans
    (hD.eq_lowEnergyLaw hn hi (he.symm.trans h₀) hW hw t ht).symm

/-- Relative entropy on every nonnegative interval for any representative
of a weak solution at the localized product datum. -/
theorem IsWeakKacSolution.low_energy_interval_of_cutoff (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hi : InitialDensity a (f 0)) (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) (h₀ : F 0 =ᵐ[volume] lowEnergyProduct a.L₀ (f 0)) :
    ∃ P : ℝ → Configuration N → Configuration N,
      (∀ t, 0 ≤ t → (∀ᵐ V ∂volume, F t V ≠ 0 → V ∈ lowEnergy (energyThreshold a.L₀) N) ∧
        EntropyPair (F t) (tensorDensity (f t)) ∧ HasWeakRelativeScore (F t) (f t) (P t)) ∧
      RelativeEntropyIntervalLaw F f P := by
  obtain ⟨G,hG,hg,_⟩ := hi.exists_unique_weak_kac hn
  obtain ⟨A,ha⟩ := hG.low_energy_entropy_evolution hn hi h hs hb hg
  have he t ht := (hF.eq_lowEnergyLaw hn hi h₀ hG hg t ht).symm
  refine ⟨lowRelativeScore a.L₀ f A,?_,ha.relative.congr he⟩
  intro t ht
  refine ⟨?_,(ha.entropy t ht).congr_left (he t ht),(ha.score t ht).2.congr (he t ht)⟩
  filter_upwards [he t ht] with V hv
  rw [← hv]
  exact fun hV => ha.support t hV

/-- The inequality as in Lemma 3.4, with both terms integrable separately. -/
theorem IsWeakKacSolution.low_energy_entropy_of_cutoff (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hi : InitialDensity a (f 0)) (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f) (h₀ : F 0 =ᵐ[volume] lowEnergyProduct a.L₀ (f 0)) :
    ∃ P : ℝ → Configuration N → Configuration N, ∀ t, 0 ≤ t →
      HasWeakRelativeScore (F t) (f t) (P t) ∧ 0 ≤ dissipation (F t) (P t) ∧
      IntervalIntegrable (fun s => dissipation (F s) (P s)) volume 0 t ∧
      IntervalIntegrable (fun s => integratedDefect (f s) (F s)) volume 0 t ∧
      normalizedEntropy (F t) (tensorDensity (f t)) ≤
        normalizedEntropy (F 0) (tensorDensity (f 0)) +
          ∫ s in (0:ℝ)..t, -dissipation (F s) (P s) + integratedDefect (f s) (F s) := by
  obtain ⟨P,hp,law⟩ := hF.low_energy_interval_of_cutoff hn hi h hs hb h₀
  exact ⟨P,fun t ht => ⟨(hp t ht).2.2,law.nonneg t ht,law.loss _ _ le_rfl ht,
    law.defect _ _ le_rfl ht,law.inequality _ _ le_rfl ht⟩⟩

end FengWangKac
