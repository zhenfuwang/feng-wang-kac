import FengWangKac.FluxTailEstimate
import FengWangKac.FluxRewriteMean
import FengWangKac.SpatialIntegrability

/-!
# Reduction of the full defect to the small-velocity term

Combine the score rewrite, the exact truncation identity, and Proposition
4.7. Continuous differentiability of the two mean fields and finiteness
of the directed defect integrals follow from the other hypotheses. The
dissipation assumption is on the absolute score of the particle law.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {f : Velocity → ℝ} {l L : ℝ}

private theorem profile_bound (hf : GaussianProfile l L f) (hl : 0 < l) (hL : 0 < L) :
    ∀ᵐ v ∂volume, f v ≤ max L l⁻¹ * exp (-‖v‖ ^ 2 / max L l⁻¹) := by
  filter_upwards [hf.upper] with v hv
  have hA := le_max_left L l⁻¹
  have hb : (max L l⁻¹)⁻¹ ≤ l := by
    simpa [one_div] using one_div_le_one_div_of_le (inv_pos.mpr hl) (le_max_right L l⁻¹)
  refine hv.trans (mul_le_mul hA (exp_le_exp.mpr ?_) (exp_pos _).le (hL.le.trans hA))
  rw [div_eq_inv_mul, mul_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)

/-- End of Section 4. The only remaining score contribution is the one
with the small-velocity flux of Definition 4.3. -/
theorem large_velocity_reduction (G H K l L : ℝ) (hK : 0 ≤ K) (hl : 0 < l) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f → Continuous f →
      ContDiff ℝ 1 (logGradient f) → FluxBounds f G H →
      EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
      HasWeakRelativeScore F f P → Integrable (dissipationDensity F (absoluteScore f P)) →
      ∀ R : ℝ, 1 ≤ R →
      integratedDefect f F ≤ integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) +
        (ε * dissipation F P +
          C * (normalizedEntropy F (tensorDensity f) / R + exp (-c * R ^ 2))) := by
  obtain ⟨c, hc, h⟩ := large_velocity_estimate G H K (max L l⁻¹) hK
    (hL.trans_le (le_max_left _ _))

  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨C, hC, hbound⟩ := h ε hε
  refine ⟨C, hC, fun {N} hN f F P hf hcont hg hb hF hs hp ha R hR => ?_⟩
  have h₀ := hF.integrable_left
  have hw := hf.fluxWeight hl hL
  have hJ := hb.meanFlux_contDiff hw hcont hg
  have hJR := hb.largeMeanFlux_contDiff hw hcont hg R
  have hd (i j : Fin N) (hne : i ≠ j) :
      Integrable (fun V => directedDefect f (V i) (V j) * F V) :=
    hp.integrable_directed h₀ hF.nonneg hs hb hne
  obtain ⟨hr,hz⟩ := hp.remainder_zero hs hg hb hd
  obtain ⟨hv,ht⟩ := spatial_integrability hp hf.pos h₀ hs hb hJ hd
  have hi := (dissipation_balance hf.pos ha ht hv hr hz).1
  rw [hp.integratedDefect_split h₀ hs hb hw hg hJ hJR hd]
  exact add_le_add le_rfl (hbound hN f F P hb (ae_of_all _ fun v => (hf.pos v).le)
    hf.mass (profile_bound hf hl hL) hF hs hp hi R hR hJR)

end FengWangKac
