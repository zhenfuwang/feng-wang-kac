import FengWangKac.SharpIMS
import FengWangKac.SharpTailEstimate

/-!
# Static entropy estimate without a logarithmic loss

The small-velocity bound is independent of the radius. Taking a radius
at least one with c R² ≥ N makes the large-velocity error at most 1/N.
The argument only uses the relative collision form.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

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

private theorem choose_radius {c : ℝ} {N : ℕ} (hc : 0 < c) (hN : 0 < N) :
    ∃ R : ℝ, 1 ≤ R ∧ exp (-c * R ^ 2) ≤ 1 / N := by
  let R := 1 + N / c
  have hn : 0 < (N : ℝ) := by positivity
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have h₁ : (N : ℝ) ≤ c * R ^ 2 := by
    rw [mul_comm, ← div_le_iff₀ hc]
    exact (le_add_of_nonneg_left zero_le_one : (N:ℝ) / c ≤ R).trans (by nlinarith)
  refine ⟨R,hR,?_⟩
  rw [neg_mul, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hn (h₁.trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))

theorem static_flux (G H K l L ε : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ)
      (P : Configuration N → Configuration N), GaussianProfile l L f →
      ContDiff ℝ (1 + 1) f → FluxBounds f G H → EntropyPair F (tensorDensity f) →
      Function.support F ⊆ lowEnergy K N → HasWeakRelativeScore F f P →
      Integrable (dissipationDensity F P) →
      integratedFluxDefect F P (collisionFlux f) (meanFlux f) ≤
        ε * dissipation F P + C * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  obtain ⟨A,hA,hsmall⟩ := small_flux_defect G H K l L (ε/2) hK hl hL (by positivity)
  obtain ⟨c,hc,h⟩ := large_velocity_estimate G H K (max L l⁻¹) hK.le
    (hL.trans_le (le_max_left _ _))
  obtain ⟨B,hB,hlarge⟩ := h (ε/2) (by positivity)
  refine ⟨A+B, by positivity, ?_⟩
  intro N hN f F P hf hdif hb hF hs hp hi
  obtain ⟨R,hR,hexp⟩ := choose_radius hc hN
  have hg := contDiff_logGradient hf.pos hdif
  have hcont := hdif.continuous
  have h₀ := hF.integrable_left
  have hw := hf.fluxWeight hl hL
  have hJ := hb.meanFlux_contDiff hw hcont hg
  have hJR := hb.largeMeanFlux_contDiff hw hcont hg R
  have hd (i j : Fin N) (hne : i ≠ j) :
      Integrable (fun V => directedDefect f (V i) (V j) * F V) :=
    hp.integrable_directed h₀ hF.nonneg hs hb hne
  rw [← hp.integratedDefect_eq h₀ hs hg hb hJ hd,
    hp.integratedDefect_split h₀ hs hb hw hg hJ hJR hd]
  have h₁ := hsmall hN f F P hf hdif hb hF hs hp hi R (zero_lt_one.trans_le hR)
  have h₂ := hlarge hN f F P hb (ae_of_all _ fun v => (hf.pos v).le)
    hf.mass (profile_bound hf hl hL) hF hs hp hi R hR hJR
  have h₃ := mul_le_mul_of_nonneg_left
    (add_le_add (div_le_self hF.entropy_nonneg hR) hexp) hB.le
  linarith only [h₁, h₂, h₃]

theorem static_tilt (G H K l L : ℝ) (hK : 0 < K) (hl : 0 < l) (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ f, GaussianProfile l L f →
      ContDiff ℝ (1+1) f → FluxBounds f G H → StaticTiltBound f N K C := by
  obtain ⟨C,hC,h⟩ := static_flux G H K l L (1/4) hK hl hL (by norm_num)
  exact ⟨C,hC,fun hN f hf hd hb F P => h hN f F P hf hd hb⟩

end FengWangKac.Sharp
