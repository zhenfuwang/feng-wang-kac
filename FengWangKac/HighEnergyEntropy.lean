import FengWangKac.ShortLogComparison
import FengWangKac.ShortTailTransfer
import FengWangKac.ParticleRatesCongr

/-!
# Lemma 3.3 for the entire evolution

The same upper Gaussian parameter determines both constants. In
particular the logarithmic derivative bounds of the initial density
are not used to choose a reference floor on the initial time interval.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff

namespace FengWangKac

open ShortTail

/-- Both entropy bounds of Lemma 3.3, with exponent 2. -/
theorem energy_branch_entropy {L : ℝ} (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ {a : InitialBounds}, a.L₀ = L → ∀ {n : ℕ}, 0 < n → ∀ f σ F,
      InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      LocallyBoundedLandau f → IsWeakKacSolution (N := n) F →
      F 0 =ᵐ[volume] tensorDensity (f 0) →
      normalizedEntropy (localizedDensity (energyCutoff (smoothCutoff L)) (F 0)
        (cutoffMass (N := n) (smoothCutoff L) (tensorDensity (f 0)))) (tensorDensity (f 0)) ≤
          2 / n * exp (-2 * (n:ℝ)) ∧
      ∀ t, 0 ≤ t → discarded L (f 0) n * normalizedEntropy
        (localizedDensity (ShortTail.weight L) (F t) (discarded L (f 0) n))
        (tensorDensity (f t)) ≤ C * exp (-2 * (n:ℝ)) := by
  obtain ⟨A,hA,hshort⟩ := ShortLog.short_comparison hL
  obtain ⟨D,hD,hlate⟩ := high_energy_entropy_after_short hL
  refine ⟨max (A+2) D,lt_max_of_lt_right hD,?_⟩
  intro a ha n hn f σ F hi h hs hb hF h₀
  subst L
  have hcongr {G H : Configuration n → ℝ} (hgh : G =ᵐ[volume] H)
      (w : Configuration n → ℝ) (q : ℝ) (g : Velocity → ℝ) :
      normalizedEntropy (localizedDensity w G q) (tensorDensity g) =
        normalizedEntropy (localizedDensity w H q) (tensorDensity g) := by
    refine normalizedEntropy_congr_left ?_ _
    filter_upwards [hgh] with V hv
    simp only [localizedDensity,hv]
  constructor
  · rw [hcongr h₀]
    exact normalizedEntropy_localized_of_gaussian hn hL hi.pos hi.mass (ae_of_all _ hi.gaussian)
      (smoothCutoff_measurable _) (smoothCutoff_range _) (smoothCutoff_one _)
  intro t ht
  obtain ⟨G,hG,hinit,hu,_⟩ := hi.exists_unique_weak_kac hn
  rw [hcongr (hu hF ((EventuallyEq.of_eq hinit).trans h₀.symm) t ht).symm]
  by_cases hl : 1/(128*π*a.L₀) ≤ t
  · exact (hlate rfl hn f σ G hi h hs hb hG hinit t hl).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  rcases ht.eq_or_lt with rfl | hp
  · rw [hinit]
    exact (ShortTail.initial_entropy hn hi).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) (exp_pos _).le)
  have ht' : t ≤ 1/(64*π*a.L₀) :=
    (le_of_not_ge hl).trans (by gcongr; norm_num)
  exact high_energy_entropy_of_pairing hn hi h hs hb hG hinit hA ht
    (hshort rfl f (h.upper_trace hi hs hb).local_inputs hn hG hinit t hp ht')

end FengWangKac
