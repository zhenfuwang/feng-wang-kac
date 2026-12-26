import FengWangKac.FisherScoreBounds
import FengWangKac.MomentQuadraticGaussian
import FengWangKac.UpperProfile

/-!
# Uniform Gaussian bounds under local Landau estimates

Fisher monotonicity, entropy and moments give constants independent
of every local profile. A cubic gradient bound and the fourteenth
moment give decay of order 5/4, enough for the exterior comparison.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac.LocalLandauInputs

theorem uniform_gaussian_upper (a : InitialBounds) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  obtain ⟨K,hK,hk⟩ := uniform_density_bound a
  obtain ⟨M,hM,hm⟩ := uniform_moment_fourteen a
  obtain ⟨G,hG,hgrad⟩ := uniform_absolute_gradient_bound a
  obtain ⟨P,hP,hp⟩ := decay_of_cubic_gradient 5 hK hG hM
  obtain ⟨C,hC,c,hc,hq⟩ := moment_radial_trace hK hM (by decide : 5 ≤ 14)
  obtain ⟨A,hA,α,hα,hg⟩ := gaussian_upper_of_superlinear a
    (by norm_num : 1 < (↑(5:ℕ):ℝ) / 4) hP hC hc
  refine ⟨A,hA,α,hα,?_⟩
  intro u h
  obtain ⟨σ,hs⟩ := h.classical
  have hu := hk u h
  have hi := hm u h
  have hcoeff (t : ℝ) (ht : 0 < t) (v : Velocity) :=
    hq _ (hs.nonneg t ht.le) (h.mass t ht.le) (hu t ht.le)
      (hi t ht.le).1 (hi t ht.le).2 v (σ t v) (hs.factor t ht v)
  refine hg u σ h.initial hs ?_ (fun t ht v => (hcoeff t ht v).2)
    (fun t ht v => (hcoeff t ht v).1)
  intro t ht
  exact hp _ (hs.nonneg t ht) (hu t ht) (h.differentiable_nonneg_time t ht)
    (hgrad u h t ht) (hi t ht).1 (hi t ht).2

theorem uniform_profile (a : InitialBounds) :
    ∃ l > (0 : ℝ), ∃ L > (0 : ℝ), ∀ u, LocalLandauInputs a u →
      ∀ t, 0 ≤ t → GaussianProfile l L (u t) := by
  obtain ⟨A,hA,α,hα,hu⟩ := uniform_gaussian_upper a
  obtain ⟨l,hl,L,hL,hg⟩ := gaussian_profile_of_upper a hA hα
  exact ⟨l,hl,L,hL,fun u h => hg u _ h.initial h.classical.choose_spec h.smooth
    h.score_continuous h.mass fun t ht => ae_of_all _ (hu u h t ht)⟩

end FengWangKac.LocalLandauInputs
