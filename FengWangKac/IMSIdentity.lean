import FengWangKac.IMSDissipation

/-!
# Integrated IMS formula

The density balance of Section 5.3 gives the exact dissipation correction
after integration, including when one of the branch masses is zero.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {F G ρ σ : Configuration N → ℝ} {K δ C : ℝ}
  {P : Configuration N → Configuration N} {f : Velocity → ℝ}

/-- The excess relative dissipation created by the localization. -/
def imsCorrection (ρ σ F : Configuration N → ℝ) (V : Configuration N) : ℝ :=
  4 * (collisionForm V (fun i => particleGradient ρ i V) +
    collisionForm V (fun i => particleGradient σ i V)) * F V / N

theorem SmoothPartition.dissipation_identity (s : SmoothPartition f δ C ρ σ)
    (h : EntropyPair F G) (hs : Function.support F ⊆ lowEnergy K N)
    (hg : Continuous (logGradient f)) (hp : HasWeakRelativeScore F f P)
    (hi : Integrable (dissipationDensity F P)) :
    Integrable (imsCorrection ρ σ F) ∧
    imsMass ρ F * dissipation (imsDensity ρ F) (imsScore ρ P) +
      imsMass σ F * dissipation (imsDensity σ F) (imsScore σ P) =
      dissipation F P + (∫ V, imsCorrection ρ σ F V) ∧
    (∫ V, imsCorrection ρ σ F V) ∈ Set.Icc 0 (4 * C / (N : ℝ) ^ 2) := by
  obtain ⟨h₀,h₁,hle⟩ := s.dissipation_le h hs hg hp hi
  have ha := h₀.const_mul (imsMass ρ F)
  have hb := h₁.const_mul (imsMass σ F)
  have he : Integrable (imsCorrection ρ σ F) := by
    refine ((ha.add hb).sub hi).congr ?_
    filter_upwards [s.dissipation_density_balance h P] with V hv
    exact sub_eq_iff_eq_add'.mpr hv
  have heq := integral_congr_ae (s.dissipation_density_balance h P)
  change _ = ∫ V, dissipationDensity F P V + imsCorrection ρ σ F V at heq
  rw [integral_add ha hb, integral_const_mul, integral_const_mul, integral_add hi he] at heq
  refine ⟨he, heq, integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [h.nonneg] with V hv
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (collisionForm_nonneg _ _) (collisionForm_nonneg _ _))) hv)
      (Nat.cast_nonneg _)
  · unfold dissipation at hle
    rw [heq] at hle
    exact le_of_add_le_add_left hle


private theorem branch_entropy_integrable (h : EntropyPair F G) (hr : Continuous ρ)
    (he : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) :
    Integrable (entropyDensity (imsDensity ρ F) G) := by
  rcases (imsMass_nonneg h.nonneg ρ).eq_or_lt with hz|hz
  · unfold entropyDensity imsDensity localizedDensity
    simp [← hz]
  exact (imsDensity_entropyPair h hr he hz).integrable

private theorem branch_entropy_weighted (h : EntropyPair F G) (hr : Continuous ρ)
    (he : ∀ V, ρ V ^ 2 + σ V ^ 2 = 1) :
    ∀ᵐ V ∂volume, imsMass ρ F * entropyDensity (imsDensity ρ F) G V =
      ρ V ^ 2 * entropyDensity F G V + ρ V ^ 2 * log (ρ V ^ 2) * F V -
        log (imsMass ρ F) * (ρ V ^ 2 * F V) := by
  filter_upwards [h.pos, imsDensity_weighted h hr he] with V hv hw
  have hl := entropyDensity_mul (fun _ => imsMass ρ F) (imsDensity ρ F) G hv
  have hr' := entropyDensity_mul (fun W => ρ W ^ 2) F G hv
  have h₀ : entropyDensity (fun W => imsMass ρ F * imsDensity ρ F W) G V =
      entropyDensity (fun W => ρ W ^ 2 * F W) G V := by
    simp only [entropyDensity, hw]
  rw [hl, hr'] at h₀
  rw [← hw] at *
  linarith only [h₀]

/-- Exact entropy formula, with zero masses included. The integral is
the entropy of the partition weights averaged under the particle law. -/
theorem SmoothPartition.entropy_identity (s : SmoothPartition f δ C ρ σ) (h : EntropyPair F G) :
    imsMass ρ F * normalizedEntropy (imsDensity ρ F) G +
      imsMass σ F * normalizedEntropy (imsDensity σ F) G =
      normalizedEntropy F G +
        (∫ V, (ρ V ^ 2 * log (ρ V ^ 2) + σ V ^ 2 * log (σ V ^ 2)) * F V) / N -
        (imsMass ρ F * log (imsMass ρ F) + imsMass σ F * log (imsMass σ F)) / N := by
  have hs V := (add_comm _ _).trans (s.square_sum V)
  have ha := (branch_entropy_integrable h s.smooth₀.continuous s.square_sum).const_mul
    (imsMass ρ F)
  have hb := (branch_entropy_integrable h s.smooth₁.continuous hs).const_mul (imsMass σ F)
  have hc := (imsMass_integrable h s.smooth₀.continuous s.square_sum).const_mul (log (imsMass ρ F))
  have hd := (imsMass_integrable h s.smooth₁.continuous hs).const_mul (log (imsMass σ F))
  have he : (fun V => (ρ V ^ 2 * log (ρ V ^ 2) + σ V ^ 2 * log (σ V ^ 2)) * F V)
      =ᵐ[volume] fun V =>
      imsMass ρ F * entropyDensity (imsDensity ρ F) G V +
      imsMass σ F * entropyDensity (imsDensity σ F) G V - entropyDensity F G V +
      log (imsMass ρ F) * (ρ V ^ 2 * F V) + log (imsMass σ F) * (σ V ^ 2 * F V) := by
    filter_upwards [branch_entropy_weighted h s.smooth₀.continuous s.square_sum,
      branch_entropy_weighted h s.smooth₁.continuous hs] with V hρ hσ
    rw [hρ, hσ]
    linarith only [congrArg (fun x => x * entropyDensity F G V) (s.square_sum V)]
  have he₁ := integral_add (((ha.add hb).sub h.integrable).add hc) hd
  have he₂ := integral_add ((ha.add hb).sub h.integrable) hc
  have he₃ := integral_sub (ha.add hb) h.integrable
  simp only [Pi.add_apply, Pi.sub_apply] at he₁ he₂ he₃
  rw [integral_congr_ae he, he₁, he₂, he₃, integral_add ha hb]
  simp only [integral_const_mul, normalizedEntropy, imsMass]
  ring

end FengWangKac
