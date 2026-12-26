import FengWangKac.IMS
import FengWangKac.RelativeScoreCongr
import FengWangKac.SpatialProfile

/-!
# Relative dissipation in Proposition 3.5

On an energy sublevel, the weak relative score controls every directed
defect. The difference of the absolute and relative dissipation densities
is integrable before either of those densities is assumed integrable.
Consequently it suffices to assume finiteness of the relative dissipation
that occurs on the right side of the estimate.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {F : Configuration N → ℝ}
  {P : Configuration N → Configuration N} {K G H l L : ℝ}

theorem HasWeakRelativeScore.absolute_iff_relative
    (hp : HasWeakRelativeScore F f P) (hf : GaussianProfile l L f)
    (hl : 0 < l) (hL : 0 < L) (hc : ContDiff ℝ (1+1) f) (hb : FluxBounds f G H)
    (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hs : Function.support F ⊆ lowEnergy K N) :
    Integrable (fun V => meanFieldDefect f V * F V) ∧
    (Integrable (dissipationDensity F (absoluteScore f P)) ↔
      Integrable (dissipationDensity F P)) := by
  have hd (i j : Fin N) (hne : i ≠ j) :=
    hp.integrable_directed hi hn hs hb hne
  obtain ⟨hv,ht⟩ := spatial_integrability hp hf.pos hi hs hb (hf.meanFlux_regular hl hL hc hb) hd
  obtain ⟨hr,hz⟩ := hp.remainder_zero hs (contDiff_logGradient hf.pos hc) hb hd
  refine ⟨hv,fun ha => (dissipation_balance hf.pos ha ht hv hr hz).1,fun h => ?_⟩
  refine (((h.sub ht).sub hv).add (hr.const_mul 2)).congr ?_
  filter_upwards with V
  simp only [Pi.add_apply,Pi.sub_apply,dissipationDensity_balance (P := P) hf.pos]
  ring

/-- Proposition 3.5 on the domain of finite entropy and finite relative
dissipation. The density may be given by an arbitrary representative. -/
theorem ims_relative_defect_estimate (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1+1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy K N) → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F P) →
      Integrable (fun V => meanFieldDefect f V * F V) ∧
      ∀ R : ℝ, 0 < R →
      integratedDefect f F ≤ dissipation F P +
        C * R * (normalizedEntropy F (tensorDensity f) + 1 / N) + C * exp (-c * R ^ 2) := by
  obtain ⟨C,c,hC,hc,h⟩ := ims_defect_estimate G H K l L hK hl hL
  refine ⟨C,c,hC,hc,?_⟩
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
  obtain ⟨hv,ha⟩ := hp'.absolute_iff_relative hf hl hL hd hb hE.integrable_left hE.nonneg hs'
  refine ⟨hv.congr (defectDensity_congr_right he.symm f),?_⟩
  rw [integratedDefect_congr_right he,dissipation_congr_left he,normalizedEntropy_congr_left he]
  exact h hn f E A hf hd hb hE hs' hp' (ha.mpr (hi.congr (dissipationDensity_congr_left he A)))

end FengWangKac
