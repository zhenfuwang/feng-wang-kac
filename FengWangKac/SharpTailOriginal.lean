import FengWangKac.SharpTailRefined
import FengWangKac.SharpSmoothTransportGaussian
import FengWangKac.OriginalPaper

/-!
# Power control from the original initial data

The weak master equation at the smoothed initial datum has a unique
solution. Its construction does not require the smoothed profile to
have energy three. One exponent works for the two master equations,
all particle counts and all sufficiently small smoothing scales.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {l L U H h T p M : ℝ} {u : ℝ → Velocity → ℝ}

theorem Reference.smooth_solution (d : Reference l L U H u)
    (hh : 0 < h) (hh' : h ≤ 1) (hn : 0 < N) :
    ∃ P : ℝ → Configuration N → ℝ, IsWeakKacSolution P ∧
      P 0 = tensorDensity (smooth h (u 0)) ∧ UniqueWeakKacFrom P := by
  have g := d.smoothed hh hh' 0 le_rfl
  have h₀ := radialInput_density g.lower g.upper g.profile g.diff.continuous N
  obtain ⟨P,hP,hb,he⟩ := h₀.realize one_pos (tensorDensity_mass_one g.profile.mass)
  refine ⟨P,hP,by simpa using he.symm,?_⟩
  intro F hF hf t ht
  exact (@unique_of_reciprocal_contraction N F P (fun _ hw => hw.reciprocal_contraction hn)
    hF hP hb hf.symm t ht).symm

theorem power_estimates_of_original (a : InitialBounds) (hT : 0 ≤ T) :
    ∃ p ∈ Ioo (1:ℝ) 2, ∃ M > (0 : ℝ), ∀ u,
      InitialDensity a (u 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v) →
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, u t v) = 1) → LocallyBoundedFisher u →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) →
      AllPowers u T p M ∧ ∀ {N : ℕ}, 0 < N → ∀ h : ℝ, 0 < h → h ≤ 1 →
        ∃ P : ℝ → Configuration N → ℝ, IsWeakKacSolution P ∧
          P 0 = tensorDensity (smooth h (u 0)) ∧ UniqueWeakKacFrom P := by
  obtain ⟨l,hl,L,hL,G,hG,H,hH,hu⟩ := reference_of_original a
  obtain ⟨p,hp,M,hM,he⟩ := all_powers hl hL hG.le hH.le hT
  refine ⟨p,hp,M,hM,?_⟩
  intro u hi hn hc hs hm hI hd
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_mass hn hc hs hm hd).exists_frame
  have d := hu u σ hi h hs (h.local_norms_of_mass_fisher hi hs hm hI)
  refine ⟨he u d ?_ hs,fun hN _ h₁ h₂ => d.smooth_solution h₁ h₂ hN⟩
  intro v
  exact hc.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
    (fun _ ht => ⟨ht,mem_univ _⟩)

end FengWangKac.Sharp
