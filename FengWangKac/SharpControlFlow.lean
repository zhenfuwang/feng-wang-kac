import FengWangKac.InitialHessianBound
import FengWangKac.LocalLandau
import FengWangKac.HigherConversion

/-! # Positive-time flux control and the conservation laws for rough data -/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace FengWangKac.Sharp

variable {l L G H T p M : ℝ}
variable {J K : ℝ} {f : Velocity → ℝ}
variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem uniform_flux_control (a : InitialBounds) (hl : 0 < l) (hL : 0 < L) :
    ∃ G > (0:ℝ), ∃ H > (0:ℝ), ∀ u σ, InitialControl a (u 0) →
      IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ T, (∀ t, 0 ≤ t → t ≤ T → GaussianProfile l L (u t)) →
      ∀ t, 0 < t → t ≤ T → FluxBounds (u t) G H := by
  obtain ⟨G,hG,hg⟩ := LocalBernstein.uniform_gradient_control a hl hL
  obtain ⟨B,hB,hb⟩ := positive_hessian_ratio_on_intervals hl hL hG.le
    (initialRatioBound_pos a).le
  refine ⟨G,hG,√B + G^2,by positivity,?_⟩
  intro u σ hi h hs hn T hp t ht htT
  have hu := LandauUpperTrace.positive_of_control h hi hs hn
  have hgrad := hg T u σ hi h hs (h.score_continuous_of_local_norms hi hs hn) hu hp
  have hH := hb T u σ h hs (fun s h => hu s h.le) (h.ratio_trace_of_control hi hs hn)
    hp hgrad t ht htT
  have hd : Differentiable ℝ (logDensity (u t)) :=
    ((h.space t ht).differentiable (by simp)).log fun v => (hu t ht.le v).ne'
  have he := (contDiff_logGradient (hu t ht.le) (h.space t ht)).differentiable le_rfl
  exact ⟨hG.le,by positivity,he,hgrad t ht.le htT,fun v =>
    Higher.logHessian_bound_of_ratio (hu t ht.le) hd he (hgrad t ht.le htT v) (hH v)⟩

theorem controlled_inputs (hi : InitialControl a (u 0)) (h : IsClassicalLandauSolution u σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (hn : LocallyBoundedLandau u) :
    LocalLandauInputs a u (InitialControl a (u 0)) := by
  refine ⟨hi,⟨σ,h⟩,hs,?_⟩
  intro T hT
  have hu := h.local_upper_of_control hi hn
  obtain ⟨l,hl,L,hL,hp⟩ := h.profiles_of_upper_control hi
    (h.mass_of_upper_control hi hs hu) hu T hT.le
  obtain ⟨G,_,H,_,hf⟩ := uniform_flux_control a hl hL
  exact ⟨l,hl,L,hL,G,H,hp,hf u σ hi h hs hn T hp⟩

end FengWangKac.Sharp
