import FengWangKac.LandauNondivergenceRates
import FengWangKac.LogHessianFrobeniusRates
import FengWangKac.OriginalRates

/-!
# The original results with the Landau equation in coordinates

The hypotheses on mass and Fisher information are the properties of
the given smooth solution recalled in Section 1.1. The local Fisher
bound can depend on the solution and the time interval. It plays no
role in the choice of constants.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-- Joint smoothness gives the slice derivatives. For a continuous
probability density each entry of the convolution is integrable. -/
theorem IsLandauSolution.of_mass {u : ℝ → Velocity → ℝ}
    (hn : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, u t v) = 1)
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) :
    IsLandauSolution u := by
  have hu (t) (ht : 0 < t) : ContDiff ℝ ∞ (u t) := Bernstein.smooth_space hs ht
  refine ⟨hn,hc,fun t ht => (hu t ht).of_le ?_,?_,?_,he⟩
  · exact WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)
  · intro t ht v
    have h : DifferentiableAt ℝ (fun r : ℝ => (r,v)) t := by fun_prop
    exact ((Bernstein.smooth_at hs ht v).differentiableAt (by simp)).comp t h
  intro t ht v p
  exact (FiniteCeiling.local_kernel (hu t ht).continuous (hn t ht.le) (hm t ht) v p).1

/-- Theorems 1.3 and 1.5, Corollary 1.4 and Proposition 1.6.
Particle existence and uniqueness are conclusions at each particle count.
The bounds apply to every representative of every weak trajectory. -/
theorem original_paper_estimates (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ D > (0 : ℝ), ∃ d > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ f, InitialDensity a (f 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ f t v) →
      ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 < t → (∫ v, f t v) = 1) → LocallyBoundedFisher f →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => f s v) t = landauContraction (f t) (f t) v + 8 * π * f t v ^ 2) →
      (∀ t, 0 ≤ t → ∀ v, c * exp (-C * ‖v‖ ^ 2) ≤ f t v ∧
        f t v ≤ C * exp (-c * ‖v‖ ^ 2) ∧ ‖logGradient (f t) v‖ ≤ C * bracket v ∧
        √(hessianSquare (logDensity (f t)) v) ≤ C * bracket v ^ 2) ∧
      ∀ {n : ℕ}, 0 < n →
        (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
          F 0 = tensorDensity (f 0) ∧ UniqueWeakKacFrom F) ∧
        ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
          F 0 =ᵐ[volume] tensorDensity (f 0) → OriginalRates K D d f F := by
  obtain ⟨K,hK,D,hD,d,hd,hr⟩ := original_rates a
  obtain ⟨c,hc,C,hC,hg⟩ := logarithmic_growth_frobenius_of_local_norms a
  refine ⟨K,hK,D,hD,d,hd,c,hc,C,hC,?_⟩
  intro f hi hp hj hs hm hI he
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_mass hp hj hs hm he).exists_frame
  have hb := h.local_norms_of_mass_fisher hi hs hm hI
  refine ⟨hg f σ hi h hs hb,?_⟩
  intro n hn
  obtain ⟨G,hG,h₀,hunique,_⟩ := hi.exists_unique_weak_kac hn
  exact ⟨⟨G,hG,h₀,hunique⟩,fun F => hr hn f σ F hi h hs hb⟩

end FengWangKac
