import FengWangKac.FirstProfile

/-!
# The differential inequality and the localized maximum principle

Both conclusions use the same constants for every solution and every
cutoff. Only the four parameters needed for the Gaussian bounds enter.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-- Lemma 2.4 and Proposition 2.5. The last three bounds on the cutoff,
the initial product and the weighted error may be any upper bounds. -/
theorem bernstein_estimates (H I : ℝ) {L J : ℝ} (hL : 0 < L) (hJ : 0 < J) :
    ∃ U : ℝ, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {a : InitialBounds},
      a.H₀ = H → a.I₀ = I → a.L₀ = L → a.L₁ = J →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      let Ψ := fun t => bernsteinPsi U (u t)
      let Y := fun t => bernsteinY U (u t)
      let p := fun t => logGradient (u t)
      (∀ t, 0 < t → ∀ v, bernsteinOperator (σ t v) (p t v) (Y t v) Ψ t v ≤
        frameQuadratic (σ t v) (p t v) / Y t v * (C + C * √(Ψ t v) - Ψ t v)) ∧
      ∀ (T M D E : ℝ) (χ : ℝ → Velocity → ℝ), 0 ≤ T → 0 ≤ E →
        ContinuousOn (Function.uncurry χ) (Ici 0 ×ˢ univ) →
        (∀ t, 0 < t → ContDiff ℝ (1+1) (χ t)) →
        (∀ t, 0 < t → ∀ v, DifferentiableAt ℝ (fun s => χ s v) t) →
        (∃ R, ∀ t ∈ Icc 0 T, ∀ v, R < ‖v‖ → χ t v = 0) →
        (∀ t ∈ Ioc 0 T, ∀ v, χ t v ∈ Icc 0 M) →
        (∀ v, χ 0 v * Ψ 0 v ≤ E) →
        (∀ t ∈ Ioc 0 T, ∀ v, 0 < χ t v →
          bracket v ^ 3 * bernsteinError (σ t v) (Y t v) χ t v ≤ D) →
        ∀ v, χ T v * Ψ T v ≤ max E (max (M * (4*C^2 + 4*C)) (4*D/c)) := by
  obtain ⟨l,hl,B,hB,hp⟩ := LocalLandauInputs.uniform_profile_first H I hL hJ
  obtain ⟨U,C,hC,c,hc,hg⟩ := bernstein_gaussian_estimates hl hB
  refine ⟨U,C,hC,c,hc,?_⟩
  intro a hH hI h₀ h₁ u σ hi h hs hb
  have hf := (h.upper_trace hi hs hb).local_inputs
  have hY := fun t ht => hg _ (hp hH hI h₀ h₁ u hf t ht) (hf.continuous t ht)
  have hy (t) (ht : 0 ≤ t) (v) := zero_lt_one.trans_le ((hY t ht).one_le v)
  have hpos := fun t (ht : 0 < t) => hf.pos t ht.le
  have he := fun t (ht : 0 < t) => h.bernstein_inequality hs hpos ht (hY t ht.le)
  have hψ := smooth_bernsteinPsi hs hpos (fun t ht => hy t ht.le)
  have hcont := continuousOn_bernsteinPsi h.continuous hf.pos hf.score_continuous hy
  refine ⟨he,?_⟩
  intro T M D E χ hT hE hχ hsp htime hsup hmax hinit herr v
  refine bernstein_localized_maximum (χ := χ) (Ψ := fun t => bernsteinPsi U (u t))
    (Y := fun t => bernsteinY U (u t)) (p := fun t => logGradient (u t)) (σ := σ) (C := C)
    hc hE hT (hχ.mul hcont) ?_ ?_ hsup hinit hmax (fun t ht => (hY t ht.1.le).one_le)
    (fun t ht w => (hY t ht.1.le).elliptic w _ (h.factor t ht.1 w))
    (fun t ht => he t ht.1) herr v
  · intro t ht
    exact ⟨hsp t ht,(Bernstein.smooth_space hψ ht).of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))⟩
  · intro t ht w
    have hw : DifferentiableAt ℝ (fun s : ℝ => (s,w)) t := by fun_prop
    refine ⟨htime t ht w,?_⟩
    exact ((Bernstein.smooth_at hψ ht w).differentiableAt (by simp)).comp t hw

end FengWangKac
