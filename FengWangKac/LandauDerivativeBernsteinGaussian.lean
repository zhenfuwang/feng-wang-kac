import FengWangKac.LandauDerivativeBernsteinRemainder

/-!
# Uniform constants for the Bernstein argument

One choice of constants works for every continuous probability density
with the given two Gaussian bounds. The statement includes the frame
estimates needed for localization of the maximum principle.
-/

noncomputable section
open Real
open scoped InnerProductSpace

namespace FengWangKac

/-- Simultaneous pointwise estimates for Lemma 2.4 and Proposition 2.5. -/
structure BernsteinGaussianBounds (U C c : ℝ) (f : Velocity → ℝ) : Prop where
  differentiable : ∀ p, Differentiable ℝ (fun x => landauQuadratic f x p)
  one_le : ∀ v, 1 ≤ bernsteinY U f v
  lower : ∀ v, c * bracket v ^ 2 ≤ bernsteinY U f v
  upper : ∀ v, bernsteinY U f v ≤ C * bracket v ^ 2
  frame : ∀ v σ, (∀ p, frameQuadratic σ p = landauQuadratic f v p) →
    (∀ p, c / bracket v ^ 3 * ‖p‖ ^ 2 ≤ frameQuadratic σ p) ∧
    (∀ p, frameQuadratic σ p ≤ C / bracket v * ‖p‖ ^ 2) ∧
    frameQuadratic σ v ≤ C / bracket v ^ 3 * ‖v‖ ^ 2
  remainder : ∀ v (H : Velocity →L[ℝ] Velocity), (∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ) →
    ∀ σ : Velocity → DiffusionFrame, (∀ x q, frameQuadratic (σ x) q = landauQuadratic f x q) →
    bernsteinRemainder U f σ v H ≤
      landauQuadratic f v (logGradient f v) / bernsteinY U f v *
        (C + C * √(bernsteinPsi U f v) - bernsteinPsi U f v)

/-- All estimates, with the constants fixed before the density. -/
theorem bernstein_gaussian_estimates {l L : ℝ} (hl : 0 < l) (hL : 0 < L) :
    ∃ U : ℝ, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ,
      GaussianProfile l L f → Continuous f → BernsteinGaussianBounds U C c f := by
  obtain ⟨A, hA, a, ha, hcoeff⟩ := landau_anisotropic_of_gaussian hL hl
  let U := 1 + log L
  let B := |1 + log L - log l| + L
  let R := L * (exp (l / 2) / (l / 2)) ^ 2
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by unfold R; positivity
  let C := max (max A B) (max (12 * A ^ 2 / a ^ 2 + 24 * π * R / a) (2 * A / a * √B))
  let c := min a (min 1 l)
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc : 0 < c := lt_min ha (lt_min zero_lt_one hl)
  refine ⟨U, C, hA.trans_le hAC, c, hc, ?_⟩
  intro f h hf
  have hq := hcoeff f (fun w => (h.pos w).le) h.mass h.upper
  have hy := h.bernstein_denominator hl hL hf
  refine ⟨hq.differentiable, fun v => (hy v).1, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hy v).2.1
  · intro v
    exact (hy v).2.2.trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))
  · intro v σ hσ
    have hv := bracket_pos v
    obtain ⟨h₁,h₂⟩ := hq.frame_bounds v σ hσ
    refine ⟨fun p => le_trans ?_ (h₁ p).1, fun p => (h₁ p).2.trans ?_, h₂.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hAC hv.le) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hAC (by positivity)) (sq_nonneg _)
  · intro v
    exact hq.bernstein_remainder v (h.pos v).le hB (hy v).1 (hy v).2.2 hR
      (h.bernstein_reaction_weight hl hL hf v)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

namespace BernsteinGaussianBounds

variable {f : Velocity → ℝ} {C c U : ℝ}

/-- The ellipticity hypothesis used at a maximum of the cutoff. -/
theorem elliptic (h : BernsteinGaussianBounds U C c f) (v : Velocity) (σ : DiffusionFrame)
    (hσ : ∀ q, frameQuadratic σ q = landauQuadratic f v q) :
    c / bracket v ^ 3 * (bernsteinY U f v * bernsteinPsi U f v) ≤
      frameQuadratic σ (logGradient f v) := by
  have hy := zero_lt_one.trans_le (h.one_le v)
  rw [bernsteinPsi, mul_div_cancel₀ _ hy.ne']
  exact (h.frame v σ hσ).1 _

theorem frame_remainder (h : BernsteinGaussianBounds U C c f)
    (v : Velocity) (H : Velocity →L[ℝ] Velocity)
    (hH : ∀ x y, ⟪H x, y⟫_ℝ = ⟪H y, x⟫_ℝ)
    (σ : Velocity → DiffusionFrame) (hσ : ∀ x q, frameQuadratic (σ x) q = landauQuadratic f x q) :
    bernsteinRemainder U f σ v H ≤
      frameQuadratic (σ v) (logGradient f v) / bernsteinY U f v *
        (C + C * √(bernsteinPsi U f v) - bernsteinPsi U f v) := by
  rw [hσ]
  exact h.remainder v H hH σ hσ

theorem psi_le_of_gradient (h : BernsteinGaussianBounds U C c f) (hc : 0 < c)
    {G : ℝ} (v : Velocity) (hg : ‖logGradient f v‖ ≤ G * bracket v) :
    bernsteinPsi U f v ≤ G ^ 2 / c := by
  have hy := zero_lt_one.trans_le (h.one_le v)
  rw [bernsteinPsi, div_le_div_iff₀ hy hc]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hg 2
  linarith only [mul_le_mul_of_nonneg_right hs hc.le,
    mul_le_mul_of_nonneg_left (h.lower v) (sq_nonneg G)]

theorem gradient_le_of_psi (h : BernsteinGaussianBounds U C c f) (hC : 0 < C)
    {I : ℝ} (v : Velocity) (hi : bernsteinPsi U f v ≤ I) :
    ‖logGradient f v‖ ≤ √C * √I * bracket v := by
  have hy := zero_lt_one.trans_le (h.one_le v)
  have hs := bernstein_score_le hC hy (logGradient f v) v (h.upper v)
  apply (div_le_iff₀ (bracket_pos v)).mp
  exact hs.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hi) (sqrt_nonneg _))

end BernsteinGaussianBounds

end FengWangKac
