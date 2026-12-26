import FengWangKac.BernsteinGradient
import FengWangKac.BernsteinIdentity
import FengWangKac.LandauCoefficients

/-!
# Uniform logarithmic gradient estimate in Proposition 1.6

First use the Bernstein identity and the Gaussian estimates at each
positive time. The spatial cutoff argument then bounds the gradient
uniformly, using continuity of the score at the initial boundary.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {U C c l L : ℝ}

/-- Lemma 2.4 with a diffusion frame representing the convolution. -/
theorem IsClassicalLandauSolution.bernstein_inequality (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hp : ∀ t, 0 < t → ∀ v, 0 < f t v)
    {t : ℝ} (ht : 0 < t) (hb : BernsteinGaussianBounds U C c (f t)) (v : Velocity) :
    bernsteinOperator (σ t v) (logGradient (f t) v) (bernsteinY U (f t) v)
      (fun s => bernsteinPsi U (f s)) t v ≤
      frameQuadratic (σ t v) (logGradient (f t) v) / bernsteinY U (f t) v *
        (C + C * √(bernsteinPsi U (f t) v) - bernsteinPsi U (f t) v) := by
  rw [h.bernstein_identity hs hp ht (fun x => zero_lt_one.trans_le (hb.one_le x))
    hb.differentiable v]
  have hf : ContDiff ℝ ∞ (f t) := Bernstein.smooth_space hs ht
  exact hb.frame_remainder v _ (logHessian_symmetric hf (hp t ht) v) (σ t) (h.factor t ht)

/-- Continuity on the closed half-space is needed for the maximum argument. -/
theorem continuousOn_bernsteinPsi (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 < f t v)
    (hg : ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hy : ∀ t, 0 ≤ t → ∀ v, 0 < bernsteinY U (f t) v) :
    ContinuousOn (Function.uncurry (fun t => bernsteinPsi U (f t))) (Ici 0 ×ˢ univ) :=
  (hg.norm.pow 2).div
    (continuousOn_const.sub (hf.log fun z hz => (hp z.1 hz.1 z.2).ne'))
    (fun z hz => (hy z.1 hz.1 z.2).ne')

/-- The gradient part of Proposition 1.6 from the two Gaussian bounds. -/
theorem log_gradient_of_gaussian_first (J : ℝ) (hl : 0 < l) (hL : 0 < L) :
    ∃ G > (0 : ℝ), ∀ {a : InitialBounds}, a.L₁ = J →
      ∀ f σ, InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → GaussianProfile l L (f t)) →
      ∀ t, 0 ≤ t → ∀ v, ‖logGradient (f t) v‖ ≤ G * bracket v := by
  obtain ⟨U,C,hC,c,hc,hg⟩ := bernstein_gaussian_estimates hl hL
  obtain ⟨G,hG,hb⟩ := bernstein_gradient_bound_first J U hC hc
  refine ⟨G,hG,?_⟩
  intro a heq
  subst J
  intro f σ hi hf hs hgrad hprof
  have hp (t) (ht : 0 ≤ t) := (hprof t ht).pos
  have hp' := fun t (ht : 0 < t) => hp t ht.le
  have hY (t) (ht : 0 ≤ t) : BernsteinGaussianBounds U C c (f t) := by
    apply hg _ (hprof t ht)
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.continuous
    · exact (hf.space t ht).continuous
  have hy (t) (ht : 0 ≤ t) (v) := zero_lt_one.trans_le ((hY t ht).one_le v)
  have hψ := smooth_bernsteinPsi hs hp' (fun t ht => hy t ht.le)
  refine hb rfl f σ hi hf hY (continuousOn_bernsteinPsi hf.continuous hp hgrad hy) ?_ ?_
    (fun t ht => hf.bernstein_inequality hs hp' ht (hY t ht.le))
  · intro t ht
    exact (Bernstein.smooth_space hψ ht).of_le
      (WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top))
  · intro t ht v
    have hi : DifferentiableAt ℝ (fun s : ℝ => (s,v)) t := by fun_prop
    exact ((Bernstein.smooth_at hψ ht v).differentiableAt (by simp)).comp t hi

theorem log_gradient_of_gaussian (a : InitialBounds) (hl : 0 < l) (hL : 0 < L) :
    ∃ G > (0 : ℝ), ∀ f σ, InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → GaussianProfile l L (f t)) →
      ∀ t, 0 ≤ t → ∀ v, ‖logGradient (f t) v‖ ≤ G * bracket v := by
  obtain ⟨G,hG,h⟩ := log_gradient_of_gaussian_first a.L₁ hl hL
  exact ⟨G,hG,h rfl⟩

/-- The uniform lower profile is obtained by comparison, independently
of any derivative bound at positive times. -/
theorem log_gradient_of_local_decay (a : InitialBounds) {A α rate s : ℝ}
    (hA : 0 < A) (hα : 0 < α) (D : ℝ) (hrate : 0 < rate) (hs : 0 < s) :
    ∃ G > (0 : ℝ), ∀ f σ, InitialDensity a (f 0) → IsClassicalLandauSolution f σ →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun z : ℝ × Velocity => logGradient (f z.1) z.2) (Ici 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → (∫ v, f t v) = 1) →
      (∀ t, 0 ≤ t → ∀ᵐ v ∂volume, f t v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      LocalMaxwellianDecay D rate s f →
      ∀ t, 0 ≤ t → ∀ v, ‖logGradient (f t) v‖ ≤ G * bracket v := by
  obtain ⟨C,hC,c,hc,ha⟩ := landau_coefficients_of_gaussian hA hα
  obtain ⟨l,hl,L,hL,hp⟩ := uniform_gaussian_profile a hC hc D hrate hs hA hα
  obtain ⟨G,hG,hg⟩ := log_gradient_of_gaussian a hl hL
  exact ⟨G,hG, fun f σ hi hf hsm hd hm hu hr =>
    hg f σ hi hf hsm hd (hp f σ hi hf (ha f σ hf hm hu) hr hm hu)⟩

end FengWangKac
