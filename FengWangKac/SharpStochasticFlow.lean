import FengWangKac.KacProfileSolution
import FengWangKac.SharpSobolevLawRate

/-! # Recovering the continuous initial datum and its stochastic particle laws -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

open KacProcess

theorem SobolevFlow.initial_data (hu : SobolevFlow (u 0) u)
    (hi : SobolevLaw L J K f) (h₀ : u 0 =ᵐ[volume] f) (hJ : 0 ≤ J) :
    SobolevData L J K (u 0) := by
  obtain ⟨g,hg,he,hg'⟩ := hi.representative hJ
  have hc : Continuous (u 0) :=
    hu.complete.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  rwa [Measure.eq_of_ae_eq (h₀.trans he.symm) hc hg]

theorem SobolevData.stochastic (hi : SobolevData L J K g) (hL : 0 < L)
    (he : g =ᵐ[volume] f) (hn : 0 < n) {F : ℝ → Configuration n → ℝ}
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f) :
    StochasticLaw (show PositiveDensity g from ⟨hi.pos,hi.mass⟩) F :=
  gaussian_stochastic_law hn _ hL hi.gaussian hF (h₀.trans (tensorDensity_congr_ae he.symm))

end FengWangKac.Sharp
