import FengWangKac.LandauNondivergence
import FengWangKac.WeakParticleRates
import FengWangKac.LandauUniqueness

/-!
# Main estimates for the coordinate Landau equation

Finite-interval norm bounds make the convolutions integrable. Thus
the input equation can be given as the single coordinate identity of
Section 1.1, without extra regularity or integrability of the coefficients.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

variable {u w : ℝ → Velocity → ℝ} {a : InitialBounds}

theorem LocallyBoundedLandau.coefficient (hb : LocallyBoundedLandau u)
    (hn : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v) (t : ℝ) (ht : 0 < t) (v : Velocity) :
    HasLandauCoefficient (u t) v := by
  obtain ⟨K,hK⟩ := hb t ht
  obtain ⟨hi,_,hu⟩ := hK t ht le_rfl
  exact MomentCoefficient.kernel_integrable ((hn t ht.le 0).trans (hu 0)) hi (hn t ht.le) hu v

theorem IsLandauSolution.of_local_norms (hn : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)) (hb : LocallyBoundedLandau u)
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) :
    IsLandauSolution u := by
  refine ⟨hn,hc,fun t ht => (Bernstein.smooth_space hs ht).of_le ?_,?_,hb.coefficient hn,he⟩
  · exact WithTop.coe_le_coe.mpr (show (1 + 1 : ℕ∞) ≤ ⊤ from le_top)
  intro t ht v
  have h : DifferentiableAt ℝ (fun r : ℝ => (r,v)) t := by fun_prop
  exact ((Bernstein.smooth_at hs ht v).differentiableAt (by simp)).comp t h

/-- Uniqueness among classical solutions of the coordinate equation. -/
theorem IsLandauSolution.eqOn_of_local_norms (hu : IsLandauSolution u)
    (hw : IsLandauSolution w) (hi : InitialDensity a (u 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hs' : ContDiffOn ℝ ∞ (Function.uncurry w) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau u) (hb' : LocallyBoundedLandau w)
    (h₀ : u 0 =ᵐ[volume] w 0) : EqOn u w (Ici 0) :=
  hu.exists_frame.choose_spec.eqOn_of_local_norms hw.exists_frame.choose_spec hi hs hs' hb hb' h₀

/-- Both entropy and marginal rates with the Landau equation written
directly as a Hessian contraction plus the Coulomb reaction. -/
theorem weak_particle_rates_of_nondivergence (a : InitialBounds) :
    ∃ K > (0 : ℝ), ∃ B > (0 : ℝ), ∃ d > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ f F,
      InitialDensity a (f 0) → (∀ t, 0 ≤ t → ∀ v, 0 ≤ f t v) →
      ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau f →
      (∀ t, 0 < t → ∀ v,
        deriv (fun s => f s v) t = landauContraction (f t) (f t) v + 8 * π * f t v ^ 2) →
      IsWeakKacSolution (N := n) F → F 0 =ᵐ[volume] tensorDensity (f 0) →
      ParticleRates K B d f F := by
  obtain ⟨K,hK,B,hB,d,hd,h⟩ := weak_particle_rates a
  refine ⟨K,hK,B,hB,d,hd,?_⟩
  intro n hn f F hi hp hc hs hb he
  obtain ⟨σ,hu⟩ := (IsLandauSolution.of_local_norms hp hc hs hb he).exists_frame
  exact h hn f σ F hi hu hs hb

end FengWangKac
