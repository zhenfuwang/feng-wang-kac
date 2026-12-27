import FengWangKac.InitialCouplingComparison
import FengWangKac.InitialDifferencePropagation
import FengWangKac.InitialSecondLocal
import FengWangKac.InitialSharp

/-!
# The initial Hessian estimate from the equation

A first Bernstein estimate controls the error in the initial score.
A second one gives a coarse local bound on second derivatives. Coupled
second differences then recover the sharp initial upper bound, even
when the initial Hessian is discontinuous. The constants in the coarse
estimates affect only how small a time window is needed on each ball.
-/

noncomputable section
open Set Real
open scoped ContDiff

namespace FengWangKac.IsClassicalLandauSolution

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

theorem sharp_control_bound (h : IsClassicalLandauSolution u σ) (hi : InitialControl a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t, 0 < t → t ≤ δ →
      ∀ v, ‖v‖ ≤ R → ∀ p : Velocity, ‖p‖ = 1 → |directionalSecond (u t) v p| ≤
        (a.L₂+a.L₁^2) * bracket v ^ 2 * u 0 v + ε := by
  obtain ⟨l,hl,L,hL,G,hG,hp,hg,hr⟩ := h.rough_initial_bounds hi hs hb
  intro R hR ε hε
  obtain ⟨K,hK,hk⟩ := hr (R+1+1)
  obtain ⟨D,hD,hc⟩ := initial_comparison_data hl hL hG (by positivity : 0 < R+1) hK
  refine InitialDifference.propagate h hi hs hR hε hK hD hk ?_
  intro t ht ht₁
  exact hc h t ht (Bernstein.smooth_space hs ht) (hp t ht.le ht₁) (hg t ht.le ht₁) (hk t ht ht₁)

theorem sharp_initial_bound (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t, 0 < t → t ≤ δ →
      ∀ v, ‖v‖ ≤ R → ∀ p : Velocity, ‖p‖ = 1 → |directionalSecond (u t) v p| ≤
        (a.L₂+a.L₁^2) * bracket v ^ 2 * u 0 v + ε :=
  sharp_control_bound h hi.control hs hb

theorem ratio_trace_of_control (h : IsClassicalLandauSolution u σ) (hi : InitialControl a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    HessianRatioTrace u (initialRatioBound a) := by
  exact InitialSharp.trace h hi hs (h.sharp_control_bound hi hs hb)

theorem initial_ratio_trace (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) :
    HessianRatioTrace u (initialRatioBound a) :=
  ratio_trace_of_control h hi.control hs hb

theorem upper_trace (h : IsClassicalLandauSolution u σ) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) : LandauUpperTrace a u :=
  ⟨hi,⟨σ,h⟩,hs,hb,h.initial_ratio_trace hi hs hb⟩

end FengWangKac.IsClassicalLandauSolution
