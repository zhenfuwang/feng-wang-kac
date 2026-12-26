import FengWangKac.FirstProfile
import FengWangKac.DirectDissipation
import FengWangKac.LocalLandauCentering

/-!
# Stretched exponential relaxation with four initial parameters

The local Hessian estimates justify integration by parts at positive
times. Only the two Gaussian estimates and the score bound enter the
coercivity, tail and entropy constants.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.LocalLandauInputs

variable {L J : ℝ}

theorem gaussian_dissipation_first (H I : ℝ) (hL : 0 < L) (hJ : 0 < J) :
    ∃ A > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J → ∀ u, LocalLandauInputs a u →
      ∀ t, 0 < t → ∀ R : ℝ, 0 < R →
      d / R ^ 3 * (velocityEntropy (u t) maxwellian - A * exp (-d * R ^ 2)) ≤
        landauEntropyDissipation (u t) := by
  obtain ⟨l,hl,B,hB,hp⟩ := uniform_profile_first H I hL hJ
  obtain ⟨G,_,hg⟩ := gradient_first H I hL hJ
  obtain ⟨C,hC,hf⟩ := entropy_le_fisher_of_gaussian hl hB
  obtain ⟨c,hc,hcov⟩ := Continuum.covariance_gap hl hB
  let A := DissipationCutoff.tailConstant B (G+1) (l / 4)
  have hA : 0 < A := DissipationCutoff.tailConstant_pos _ _ _
  have hd : 0 < min (c / (16 * C)) (l / 4) := by positivity
  refine ⟨C / c * A,by positivity,_,hd,?_⟩
  intro a hH hI h₀ h₁ u h t ht R hR
  have hprof := hp hH hI h₀ h₁ u h t ht.le
  have hgrad := hg hH hI h₀ h₁ u h t ht.le
  have hs : ContDiff ℝ 1 (u t) := (h.classical.choose_spec.space t ht).of_le (by simp)
  have hE := hf (u t) hprof hs G hgrad
  obtain ⟨_,hD⟩ := h.continuum_data ht
  have hP := Continuum.coercivity hD (h.continuum_centered ht) fun x =>
    hcov (u t) hprof x (hD.fixed_cross_int x)
  refine dissipation_algebra hC hc hA hR
    (landauEntropyDissipation_nonneg fun v => (h.pos t ht.le v).le) hd
    (min_le_left _ _) (min_le_right _ _) hE hP ?_
  refine DissipationCutoff.integrated (by positivity) hB (h.pos t ht.le) ?_ ?_
    hD.difference_int (h.dissipation_integrable ht) hR
  · intro v
    rw [maxwellianScore, logGradient_maxwellian_ratio (hs.differentiable le_rfl)
      (h.pos t ht.le), add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (hgrad v) (norm_le_bracket v))
  · rw [show 4 * (l / 4) = l by ring]
    exact hprof.upper

theorem relaxation_first (H I : ℝ) (hL : 0 < L) (hJ : 0 < J) :
    ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J → ∀ u, LocalLandauInputs a u →
      EquilibriumRelaxation D d (fun t => velocityEntropy (u t) maxwellian) := by
  obtain ⟨l,hl,B,hB,hp⟩ := uniform_profile_first H I hL hJ
  obtain ⟨A,_,d,hd,hD⟩ := gaussian_dissipation_first H I hL hJ
  obtain ⟨D,hC,hr⟩ := equilibriumRelaxation_of_gaussian (A := A) hl hB hd
  refine ⟨D,hC,d,hd,?_⟩
  intro a hH hI h₀ h₁ u h
  have hi := h.entropy_identity
  refine hr u (hp hH hI h₀ h₁ u h 0 le_rfl) h.entropy_continuous
    (fun t ht => (hi t ht).2.differentiableAt) ?_
  intro t ht R hR
  rw [(hi t ht).2.deriv,neg_mul]
  exact neg_le_neg (hD hH hI h₀ h₁ u h t ht R hR)

end FengWangKac.LocalLandauInputs
