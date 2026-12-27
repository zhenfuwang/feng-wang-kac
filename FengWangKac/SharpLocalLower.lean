import FengWangKac.SharpLowerSign
import FengWangKac.SharpLowerControl

/-!
# Sharp lower bounds for all marginal orders at the same time

The initial law can be any centered non-isotropic Gaussian of energy three.
The time, constants and particle threshold precede the choice of particle
solution and marginal size. Both the distance and the entropy are unnormalized.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp

open Lower
variable {A : Velocity →L[ℝ] Velocity} {u : ℝ → Velocity → ℝ} {T : ℝ}

theorem sharp_local_lower (hg : Anisotropic A (u 0))
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hj : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, u t v) = 1) (hI : LocallyBoundedFisher u)
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2)
    (hT : 0 < T) : ∃ t ∈ Ioc 0 T, SharpAt u t := by
  obtain ⟨b,hi⟩ := hg.initial
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_mass hp hj hs hm he).exists_frame
  have hb := h.local_norms_of_mass_fisher hi hs hm hI
  obtain ⟨l,L,D,p,M,J,hc⟩ := Lower.control hi h hs hb
  have hf := (hc.profiles hi 0 ⟨le_rfl,zero_le_one⟩).1
  exact hc.sharpness hi hg.symm.admissible
    (hg.pairMean_neg hc.window.lower hc.window.upper hf hi).ne hT

end FengWangKac.Sharp
