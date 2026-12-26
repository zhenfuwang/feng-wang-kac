import FengWangKac.BranchEntropy
import FengWangKac.RareEvent

/-!
# Entropy of a two-part IMS localization

The normalization cost is at most log 2 per system. Both the mass and the
entropy identities apply even if one branch has zero probability.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ} {F G ρ σ : Configuration N → ℝ}

def imsMass (ρ F : Configuration N → ℝ) := ∫ V, ρ V ^ 2 * F V

def imsDensity (ρ F : Configuration N → ℝ) :=
  localizedDensity (fun V => ρ V ^ 2) F (imsMass ρ F)

theorem imsMass_nonneg (h : ∀ᵐ V ∂volume, 0 ≤ F V) (ρ : Configuration N → ℝ) :
    0 ≤ imsMass ρ F :=
  integral_nonneg_of_ae (h.mono fun _ hv => mul_nonneg (sq_nonneg _) hv)

private theorem ims_range (hp : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) (V : Configuration N) :
    ρ V ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, (le_add_of_nonneg_right (sq_nonneg (σ V))).trans_eq (hp V)⟩

theorem imsMass_integrable (h : EntropyPair F G) (hr : Continuous ρ)
    (hp : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) : Integrable (fun V => ρ V ^ 2 * F V) := by
  apply h.integrable_left.bdd_mul' (hr.pow 2).aestronglyMeasurable (c := 1)
  filter_upwards with V
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (ims_range hp V).2

theorem imsMass_add (h : EntropyPair F G) (hr : Continuous ρ) (hs : Continuous σ)
    (hp : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) : imsMass ρ F + imsMass σ F = 1 := by
  have hp' (V) := (add_comm _ _).trans (hp V)
  rw [imsMass, imsMass, ← integral_add (imsMass_integrable h hr hp) (imsMass_integrable h hs hp')]
  simpa only [← add_mul, hp, one_mul] using h.mass

theorem imsMass_zero (h : EntropyPair F G) (hr : Continuous ρ)
    (hp : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) (hz : imsMass ρ F = 0) :
    (fun V => ρ V ^ 2 * F V) =ᵐ[volume] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae (h.nonneg.mono fun _ hv => mul_nonneg (sq_nonneg _) hv)
    (imsMass_integrable h hr hp)).mp hz

theorem imsDensity_entropyPair (h : EntropyPair F G) (hr : Continuous ρ)
    (hp : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) (hz : 0 < imsMass ρ F) :
    EntropyPair (imsDensity ρ F) G :=
  ⟨h.nonneg.mono fun _ hv => div_nonneg (mul_nonneg (sq_nonneg _) hv) hz.le,
    h.pos, integral_localizedDensity hz rfl, h.reference_mass,
    integrable_entropyDensity_localized hz (hr.pow 2).measurable
      (ae_of_all _ (ims_range hp)) h.integrable_left h.pos h.integrable⟩

private theorem ims_scale (h : EntropyPair F G) (hr : Continuous ρ)
    (hp : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) :
    imsMass ρ F * normalizedEntropy (imsDensity ρ F) G =
      normalizedEntropy (fun V => ρ V ^ 2 * F V) G - imsMass ρ F * log (imsMass ρ F) / N := by
  rcases (imsMass_nonneg h.nonneg ρ).eq_or_lt with hz | hz
  · have he : (∫ V, entropyDensity (fun W => ρ W ^ 2 * F W) G V) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [imsMass_zero h hr hp hz.symm] with V hv
      change ρ V ^ 2 * F V = 0 at hv
      simp [entropyDensity, hv]
    simp [normalizedEntropy, he, ← hz]
  have hi := imsDensity_entropyPair h hr hp hz
  have he : (fun V => ρ V ^ 2 * F V) = fun V => imsMass ρ F * imsDensity ρ F V := by
    funext V
    exact (mul_div_cancel₀ _ hz.ne').symm
  have he' : entropyDensity (fun V => ρ V ^ 2 * F V) G =ᵐ[volume]
      fun V => imsMass ρ F * entropyDensity (imsDensity ρ F) G V +
        imsMass ρ F * log (imsMass ρ F) * imsDensity ρ F V := by
    rw [he]
    filter_upwards [h.pos] with V hv
    exact entropyDensity_mul (fun _ => imsMass ρ F) (imsDensity ρ F) G hv
  rw [normalizedEntropy, normalizedEntropy, integral_congr_ae he',
    integral_add (hi.integrable.const_mul _) (hi.integrable_left.const_mul _),
    integral_const_mul, integral_const_mul, hi.mass]
  ring

private theorem ims_binary {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1) :
    -(p * log p + q * log q) ≤ log 2 := by
  have h := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hp) (Set.mem_Ici.mpr hq)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [← mul_add, hs, mul_one, one_div, log_inv] at h
  linarith

/-- The loss through the partition is bounded independently of the two masses. -/
theorem imsEntropy_le (h : EntropyPair F G) (hr : Continuous ρ) (hs : Continuous σ)
    (hp : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) :
    imsMass ρ F * normalizedEntropy (imsDensity ρ F) G +
      imsMass σ F * normalizedEntropy (imsDensity σ F) G ≤
        normalizedEntropy F G + log 2 / N := by
  have hp' (V) := (add_comm _ _).trans (hp V)
  have hb := ims_binary (imsMass_nonneg h.nonneg ρ) (imsMass_nonneg h.nonneg σ)
    (imsMass_add h hr hs hp)
  have hi {r s : Configuration N → ℝ} (hc : Continuous r)
      (he : ∀ V, r V ^ 2 + s V ^ 2 = 1) :
      Integrable (entropyDensity (fun V => r V ^ 2 * F V) G) :=
    integrable_entropyDensity_mul (hc.pow 2).measurable (ae_of_all _ (ims_range he))
      h.integrable_left h.pos h.integrable
  have he : normalizedEntropy (fun V => ρ V ^ 2 * F V) G +
      normalizedEntropy (fun V => σ V ^ 2 * F V) G ≤ normalizedEntropy F G := by
    rw [normalizedEntropy, normalizedEntropy, normalizedEntropy, ← mul_add,
      ← integral_add (hi hr hp) (hi hs hp')]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine integral_mono_ae ((hi hr hp).add (hi hs hp')) h.integrable ?_
    filter_upwards [h.nonneg, h.pos] with V hv hg
    have hneg {r s : Configuration N → ℝ} (he : ∀ W, r W ^ 2 + s W ^ 2 = 1) :
        r V ^ 2 * log (r V ^ 2) * F V ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (log_nonpos (sq_nonneg _) (ims_range he V).2)) hv
    rw [entropyDensity_mul (fun W => ρ W ^ 2) F G hg,
      entropyDensity_mul (fun W => σ W ^ 2) F G hg]
    linarith only [hneg hp, hneg hp', congrArg (fun x => x * entropyDensity F G V) (hp V)]
  rw [ims_scale h hr hp, ims_scale h hs hp']
  have hb' := div_le_div_of_nonneg_right hb (Nat.cast_nonneg N)
  rw [neg_div, add_div] at hb'
  linarith only [he, hb']

end FengWangKac
