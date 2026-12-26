import FengWangKac.LocalLandau
import FengWangKac.LocalLandauGradient
import FengWangKac.LocalLandauHessian
import FengWangKac.LocalLandauProfile
import FengWangKac.HigherConversion

/-!
# Finite-interval Gaussian and logarithmic estimates from boundedness

Mass conservation or a local Gaussian upper bound suffices, together
with the uniform density bound, classical solution and initial traces.
The logarithmic derivatives are estimated on each bounded interval
before any large-time information on the solution is used.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.IsClassicalLandauSolution

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {K : ℝ}

private theorem local_inputs (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hK : 0 < K) (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K)
    (hm : ∀ t, 0 ≤ t → (∫ v, f t v) = 1) (hu : LocalGaussianUpper f) :
    LocalLandauInputs a f := by
  obtain ⟨hp,hprofiles⟩ := h.local_profiles hi hK hb hm hu
  have hd (t) (ht : 0 ≤ t) : Differentiable ℝ (logDensity (f t)) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.log_diff
    · exact ((h.space t ht).differentiable (by simp)).log fun v => (hp t ht.le v).ne'
  have hg (t) (ht : 0 ≤ t) : Differentiable ℝ (logGradient (f t)) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hi.gradient_diff
    · exact (contDiff_logGradient (hp t ht.le) (h.space t ht)).differentiable le_rfl
  have hc := continuousOn_logGradient_of_continuous_hessian hp h.continuous hd hg hh
  have hr := continuousOn_hessianRatio hp hd hg hc hh
  refine ⟨hi,⟨σ,h⟩,hs,?_⟩
  intro T hT
  obtain ⟨l,hl,L,hL,hKL,hpT⟩ := hprofiles T hT.le
  obtain ⟨G,hG,hgrad⟩ := LocalBernstein.gradient_bound hi h hs hc hp
    (fun t ht v => (hb t ht v).trans hKL) hl hL hpT
  obtain ⟨B,hB,hH⟩ := LocalBernstein.ratio_bound hl hL hG.le
    (I := 3 * (a.L₂ + a.L₁ ^ 2) ^ 2) (by positivity) h hs (fun t ht => hp t ht.le)
    hc hr hi.hessianRatio_bound hpT hgrad
  refine ⟨l,hl,L,hL,G,√B + G^2,hpT,?_⟩
  intro t ht htT
  have h₁ := hgrad t ht.le htT
  have h₂ := hH t ht.le htT
  exact ⟨hG.le,by positivity,hg t ht.le,h₁,fun v =>
    Higher.logHessian_bound_of_ratio (hp t ht.le) (hd t ht.le) (hg t ht.le) (h₁ v) (h₂ v)⟩

/-- With a local Gaussian upper bound, no mass hypothesis is needed. -/
theorem local_landau_of_upper (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hK : 0 < K) (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K)
    (hu : LocalGaussianUpper f) : LocalLandauInputs a f :=
  h.local_inputs hi hs hh hK hb (h.mass_of_local_upper hi hs hu) hu

/-- Alternatively the mass normalization yields a local Gaussian
upper bound from the widening supersolution. -/
theorem local_landau_of_mass (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hK : 0 < K) (hb : ∀ t, 0 ≤ t → ∀ v, f t v ≤ K)
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1) : LocalLandauInputs a f := by
  refine h.local_inputs hi hs hh hK hb ?_ (h.local_upper_of_mass hi hK hm hb)
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · exact hi.mass
  · exact hm t ht

end FengWangKac.IsClassicalLandauSolution
