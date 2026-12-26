import FengWangKac.Localization

/-!
# Finiteness of localized entropies

The map r ↦ r log r extends continuously across zero. Multiplying a density
by a bounded nonnegative function therefore preserves finiteness of relative
entropy, including for cutoffs which vanish on a set of positive mass.
-/

noncomputable section

open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {F G χ : Configuration N → ℝ}

theorem entropyDensity_mul (r : Configuration N → ℝ) (F G : Configuration N → ℝ)
    {V : Configuration N} (hG : 0 < G V) :
    entropyDensity (fun x => r x * F x) G V =
      r V * entropyDensity F G V + r V * log (r V) * F V := by
  unfold entropyDensity
  by_cases hr : r V = 0
  · simp [hr]
  by_cases hF : F V = 0
  · simp [hF]
  rw [mul_div_assoc, log_mul hr (div_ne_zero hF hG.ne')]
  ring

theorem integrable_entropyDensity_mul {r : Configuration N → ℝ} {b : ℝ}
    (hr : Measurable r) (hb : ∀ᵐ V ∂volume, r V ∈ Icc 0 b)
    (hF : Integrable F) (hG : ∀ᵐ V ∂volume, 0 < G V)
    (hH : Integrable (entropyDensity F G)) :
    Integrable (entropyDensity (fun V => r V * F V) G) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have h₁ := hH.bdd_mul' hr.aestronglyMeasurable (c := b) (by
    filter_upwards [hb] with V h
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have h₂ := hF.bdd_mul' (hr.mul hr.log).aestronglyMeasurable
    (c := M) (hb.mono fun V h => hM (r V) h)
  refine (h₁.add h₂).congr ?_
  filter_upwards [hG] with V hg
  exact (entropyDensity_mul r F G hg).symm

theorem integrable_entropyDensity_localized {p : ℝ} (hp : 0 < p)
    (hχ : Measurable χ) (hb : ∀ᵐ V ∂volume, χ V ∈ Icc 0 1)
    (hF : Integrable F) (hG : ∀ᵐ V ∂volume, 0 < G V)
    (hH : Integrable (entropyDensity F G)) :
    Integrable (entropyDensity (localizedDensity χ F p) G) := by
  have he : localizedDensity χ F p = fun V => (χ V / p) * F V := by
    funext V
    unfold localizedDensity
    ring
  rw [he]
  apply integrable_entropyDensity_mul (b := 1 / p) (hχ.div_const p) _ hF hG hH
  filter_upwards [hb] with V h
  exact ⟨div_nonneg h.1 hp.le, div_le_div_of_nonneg_right h.2 hp.le⟩

theorem PreservesEnergyLaw.integrable (h : PreservesEnergyLaw F G) (hi : Integrable F) :
    Integrable G := by
  simpa only [one_mul] using (h (fun _ => 1) measurable_const (hi.const_mul 1)).1

end FengWangKac
