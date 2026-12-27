import FengWangKac.SharpSquareRelaxation
import FengWangKac.SharpSmooth
import FengWangKac.OriginalPaperTopology

/-! # A directional second moment above two forces exponential growth -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}

variable {a : InitialBounds}

theorem second_moment_growth (hi : InitialDensity a (u 0)) (he₀ : ‖e‖ = 1)
    (hv : 2 < directional (u 0) e)
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hj : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, u t v) = 1) (hI : LocallyBoundedFisher u)
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) : Growth u := by
  have hu := IsLandauSolution.of_mass hp hj hs hm he
  obtain ⟨σ,h⟩ := hu.exists_frame
  have hn := h.local_norms_of_mass_fisher hi hs hm hI
  obtain ⟨l,hl,L,hL,_,_,_,_,hr⟩ := reference_of_original a
  obtain ⟨A,_,d,hd,r,_,B,_,heq⟩ :=
    SectionSix.equilibrium a.H₀ a.I₀ a.gaussian_pos a.gradient_pos
  exact growth_of_relaxation hl hL (hr u σ hi h hs hn).profile
    (distance_limit hd (heq rfl rfl rfl rfl u hi hu hs hm hI)) he₀ hv

theorem growth_of_continuity (hi : InitialDensity a (u 0)) (he₀ : ‖e‖ = 1)
    (hv : 2 < directional (u 0) e)
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hc : ContinuousLandauC0 u) (hl : ContinuousLandauL1 u)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) : Growth u := by
  have hb := local_norms_of_continuity hc hl
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_local_norms hp hc.joint hs hb he).exists_frame
  obtain ⟨hm,hI⟩ := (h.local_norms_iff_mass_fisher hi hs).mp hb
  exact second_moment_growth hi he₀ hv hp hc.joint hs (fun t ht => hm t ht.le)
    (.of_bound (I := a.I₀) (fun t ht => hI t ht.le)) he

end FengWangKac.Sharp.Square
