import FengWangKac.SharpStatic
import FengWangKac.DefectRelative

/-!
# The improved static estimate for the integrated defect

Changing the density on a null set preserves the weak relative score.
This lets us apply the estimate under almost-everywhere energy localization.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.Sharp

theorem static_defect (G H K l L ε : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) (hε : 0 < ε) :
    ∃ C > (0 : ℝ),
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1+1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy K N) → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F P) →
      Integrable (fun V => meanFieldDefect f V * F V) ∧
      integratedDefect f F ≤ ε * dissipation F P +
        C * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨C,hC,h⟩ := static_flux G H K l L ε hK hl hL hε
  refine ⟨C,hC,?_⟩
  intro n hn f D A hf hd hb hD hs hp hi
  let E := (lowEnergy K n).indicator D
  have he : D =ᵐ[volume] E := by
    filter_upwards [hs] with V hv
    by_cases hz : D V = 0
    · simp [E,Set.indicator,hz]
    exact (Set.indicator_of_mem (hv hz) D).symm
  have hs' : Function.support E ⊆ lowEnergy K n := Set.support_indicator_subset
  have hE := hD.congr_left he
  have hp' := hp.congr he
  obtain ⟨hv,_⟩ := hp'.absolute_iff_relative hf hl hL hd hb hE.integrable_left hE.nonneg hs'
  refine ⟨hv.congr (defectDensity_congr_right he.symm f),?_⟩
  rw [integratedDefect_congr_right he,dissipation_congr_left he,normalizedEntropy_congr_left he]
  have hdir (i j : Fin n) (hne : i ≠ j) :=
    hp'.integrable_directed hE.integrable_left hE.nonneg hs' hb hne
  rw [hp'.integratedDefect_eq hE.integrable_left hs' (contDiff_logGradient hf.pos hd)
    hb (hf.meanFlux_regular hl hL hd hb) hdir]
  exact h hn f E A hf hd hb hE hs' hp' (hi.congr (dissipationDensity_congr_left he A))

end FengWangKac.Sharp
