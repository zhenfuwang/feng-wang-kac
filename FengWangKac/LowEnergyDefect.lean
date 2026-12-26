import FengWangKac.DefectRelative
import FengWangKac.LowEnergyWeak

/-!
# The defect bound with constants fixed by the initial data

Proposition 3.5 is a spatial statement. The particle argument can be any
probability density on the low-energy sublevel with finite relative entropy
and a weak relative score of finite dissipation. Only the reference density
has to follow the Landau evolution. For weak solutions at the cutoff product
datum, Lemma 3.4 supplies all these hypotheses for almost every time.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-- A single pair of constants works for every positive time, particle
count, low-energy probability density and truncation radius. -/
theorem defect_estimate_of_local_norms (a : InitialBounds) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ u σ, InitialDensity a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 < t → ∀ {N : ℕ}, 0 < N → ∀ (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N),
      (∀ᵐ V ∂volume, 0 ≤ F V) → (∫ V, F V) = 1 →
      (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy (energyThreshold a.L₀) N) →
      Integrable (entropyDensity F (tensorDensity (u t))) →
      HasWeakRelativeScore F (u t) P → Integrable (dissipationDensity F P) →
      Integrable (fun V => meanFieldDefect (u t) V * F V) ∧
      ∀ R : ℝ, 0 < R → integratedDefect (u t) F ≤ dissipation F P +
        C * R * (normalizedEntropy F (tensorDensity (u t)) + 1 / N) + C * exp (-c * R ^ 2) := by
  obtain ⟨l,hl,L,hL,G,_,H,_,hg⟩ := LandauUpperTrace.uniform_estimates a
  obtain ⟨C,c,hC,hc,h⟩ := ims_relative_defect_estimate G H (energyThreshold a.L₀) l L
    (zero_lt_one.trans (energyThreshold_gt_one a.gaussian_pos)) hl hL
  refine ⟨C,hC,c,hc,?_⟩
  intro u σ hi hu hs hb t ht n hn F P hp hm hk he hP hd
  obtain ⟨hf,hb'⟩ := hg u (hu.upper_trace hi hs hb) t ht.le
  have hF : EntropyPair F (tensorDensity (u t)) :=
    ⟨hp,ae_of_all _ (tensorDensity_pos hf.pos),hm,tensorDensity_mass_one hf.mass,he⟩
  exact h hn (u t) F P hf (hu.space t ht) hb' hF hk hP hd

/-- Lemma 3.4 and Proposition 3.5 together, for any weak solution whose
initial law agrees almost everywhere with the low-energy product law. The
exceptional set of times can be chosen independently of the radius. -/
theorem low_energy_weak_defect (a : InitialBounds) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ u σ (F : ℝ → Configuration N → ℝ),
      InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      IsWeakKacSolution F → F 0 =ᵐ[volume] lowEnergyProduct a.L₀ (u 0) →
      ∃ P : ℝ → Configuration N → Configuration N,
        (∀ t, 0 ≤ t → HasWeakRelativeScore (F t) (u t) (P t)) ∧
        RelativeEntropyIntervalLaw F u P ∧
        ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ R : ℝ, 0 < R →
          integratedDefect (u t) (F t) ≤ dissipation (F t) (P t) +
            C * R * (normalizedEntropy (F t) (tensorDensity (u t)) + 1 / N) +
            C * exp (-c * R ^ 2) := by
  obtain ⟨C,hC,c,hc,h⟩ := defect_estimate_of_local_norms a
  refine ⟨C,hC,c,hc,?_⟩
  intro n hn u σ F hi hu hs hb hF h₀
  obtain ⟨P,hp,he⟩ := hF.low_energy_interval_of_cutoff hn hi hu hs hb h₀
  refine ⟨P,fun t ht => (hp t ht).2.2,he,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,he.spatial] with t ht hd
  obtain ⟨hk,hpair,hP⟩ := hp t (le_of_lt ht)
  exact (h u σ hi hu hs hb t ht hn (F t) (P t) hpair.nonneg hpair.mass hk
    hpair.integrable hP hd.1).2

end FengWangKac
