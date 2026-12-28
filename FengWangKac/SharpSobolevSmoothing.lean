import FengWangKac.SharpSmoothMomentTrace
import FengWangKac.SharpSobolevPowers

/-! # The smoothing lemma for weak logarithmic initial derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

theorem smoothing_of_sobolev (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) :
    ∃ l > (0:ℝ), ∃ U > (0:ℝ), ∃ G > (0:ℝ), ∃ H > (0:ℝ),
    ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
    ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∀ t, 0 ≤ t →
        Slice (lowerScale l U) (upperScale l U) (2 * G) (curvatureScale G H) (smooth h (u t)) ∧
        ∀ p : ℝ, 1 ≤ p →
          Integrable (fun v => |smooth h (u t) v / u t v - 1| ^ p * u t v) ∧
          Integrable (fun v => |u t v / smooth h (u t) v - 1| ^ p * smooth h (u t) v) ∧
          weightedNorm (u t) (fun v => smooth h (u t) v / u t v - 1) p +
            weightedNorm (smooth h (u t)) (fun v => u t v / smooth h (u t) v - 1) p ≤
              ratioConstant l U G H p * h^2) ∧
      (∀ t, 0 < t → SmoothedEquations u h t
        (comparisonScale l U G H) (2 * linearScale l U G H)) := by
  obtain ⟨l,hl,U,hU,G,hG,H,hH,hr⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  refine ⟨l,hl,U,hU,G,hG,H,hH,?_⟩
  intro u hi hu h hh hh'
  have hv := hu.complete
  have hc : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have ht (v) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hv.joint.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hz =>
      ⟨hz,mem_univ _⟩
  have ha := hi.control hc hL hJ hK
  have d := hr u ha hv.trajectory hv.smooth hv.norms
  obtain ⟨σ,hσ⟩ := hv.trajectory.exists_frame
  have hg := hσ.gradient_continuous_of_local_norms ha hv.smooth hv.norms
  exact ⟨fun t h₁ => ⟨d.averaged ht hg hh hh' t h₁,
    fun p hp => d.smooth_moment ht hp hh hh' t h₁⟩,d.equations hh hh'⟩

end FengWangKac.Sharp
