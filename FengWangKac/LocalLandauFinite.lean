import FengWangKac.LocalLandauFiniteGradient
import FengWangKac.LocalLandauFiniteProfile
import FengWangKac.LocalLandau
import FengWangKac.LocalLandauHessian
import FengWangKac.HigherConversion

/-!
# Local Landau inputs without a uniform density ceiling

Each bounded time interval has its own Gaussian and logarithmic
estimates. Only the positivity argument joins the intervals, giving
global continuity of the score and normalized Hessian.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.IsClassicalLandauSolution

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem local_landau_of_local_upper (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hu : LocalGaussianUpper f) : LocalLandauInputs a f := by
  have hprofiles := h.profiles_of_local_upper hi (h.mass_of_local_upper hi hs hu) hu
  have hp (t : ℝ) (ht : 0 ≤ t) : ∀ v, 0 < f t v := by
    obtain ⟨_,_,_,_,hg⟩ := hprofiles t ht
    exact (hg t ht le_rfl).pos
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
  obtain ⟨l,hl,L,hL,hpT⟩ := hprofiles T hT.le
  obtain ⟨G,hG,hgrad⟩ := LocalBernstein.finite_gradient_bound hi h hs hc hp hl hL hpT
  obtain ⟨B,hB,hH⟩ := LocalBernstein.ratio_bound hl hL hG.le
    (I := 3 * (a.L₂ + a.L₁ ^ 2) ^ 2) (by positivity) h hs (fun t ht => hp t ht.le)
    hc hr hi.hessianRatio_bound hpT hgrad
  refine ⟨l,hl,L,hL,G,√B + G^2,hpT,?_⟩
  intro t ht htT
  have h₁ := hgrad t ht.le htT
  have h₂ := hH t ht.le htT
  exact ⟨hG.le,by positivity,hg t ht.le,h₁,fun v =>
    Higher.logHessian_bound_of_ratio (hp t ht.le) (hd t ht.le) (hg t ht.le) (h₁ v) (h₂ v)⟩

/-- Mass normalization and a density bound on each finite interval
yield all local inputs, with no control of the growth of those bounds. -/
theorem local_landau_of_local_bound (h : IsClassicalLandauSolution f σ) (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hh : ContinuousOn (fun z : ℝ × Velocity => logHessian (f z.1) z.2) (Ici 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hb : ∀ T : ℝ, 0 < T → ∃ K, ∀ t, 0 ≤ t → t ≤ T → ∀ v, f t v ≤ K) :
    LocalLandauInputs a f :=
  h.local_landau_of_local_upper hi hs hh (h.local_upper_of_local_bound hi hm hb)

end FengWangKac.IsClassicalLandauSolution
