import FengWangKac.KacTestTime
import FengWangKac.ParticleMollifierBasic

/-!
# Mollification of the integrated master equation

A translated mollifier is a time-independent weak test. When its closed
support avoids collisions, the derivative of the smoothed density is a
continuous observable of the solution.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ContDiff Topology

namespace FengWangKac

variable {N : ℕ}

/-- The observation velocity is the first argument. -/
def particleBumpTest (n : ℕ) (V W : Configuration N) : ℝ := particleBump n (V - W)

def particleMollifiedRate (n : ℕ) (F : Configuration N → ℝ) (V : Configuration N) : ℝ :=
  ∫ W, kacGenerator (particleBumpTest n V) W * F W

theorem particleBumpTest_smooth (n : ℕ) (V : Configuration N) :
    ContDiff ℝ ∞ (particleBumpTest n V) :=
  (particleBump_smooth n).comp (contDiff_const.sub contDiff_id)

theorem particleBumpTest_tsupport {n : ℕ} {V W : Configuration N}
    (h : W ∈ tsupport (particleBumpTest n V)) : ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) := by
  have hs : tsupport (particleBumpTest n V) ⊆ closedBall V (1 / ((n : ℝ) + 1)) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro X hX
    have hx : V - X ∈ Function.support (particleBump n) := hX
    rw [particleBump_support,mem_ball,dist_zero_right] at hx
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact hx.le
  rw [← dist_eq_norm,dist_comm,← mem_closedBall]
  exact hs h

theorem particleBumpTest_compact (n : ℕ) (V : Configuration N) :
    HasCompactSupport (particleBumpTest n V) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall V (1 / ((n : ℝ) + 1))) ?_
  intro W hW
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact particleBumpTest_tsupport (subset_tsupport _ hW)

namespace IsWeakKacSolution

variable {F : ℝ → Configuration N → ℝ}

theorem continuous_particleMollify_time (hF : IsWeakKacSolution F) (n : ℕ) (V : Configuration N)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t => particleMollify n (F t) V) (Icc 0 T) :=
  hF.continuous_compact_test (particleBumpTest_smooth n V) (particleBumpTest_compact n V) hT

theorem continuous_particleMollifiedRate_time (hF : IsWeakKacSolution F)
    {n : ℕ} {V : Configuration N}
    (hs : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → Function.Injective W)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t => particleMollifiedRate n (F t) V) (Icc 0 T) :=
  hF.continuous_compact_test
    (contDiff_kacGenerator (particleBumpTest_smooth n V)
      (fun W hW => hs W (particleBumpTest_tsupport hW)))
    (compact_kacGenerator (particleBumpTest_compact n V)) hT

theorem hasDerivAt_particleMollify_time (hF : IsWeakKacSolution F)
    {n : ℕ} {V : Configuration N}
    (hs : ∀ W, ‖V - W‖ ≤ 1 / ((n : ℝ) + 1) → Function.Injective W)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => particleMollify n (F s) V) (particleMollifiedRate n (F t) V) t :=
  hF.hasDerivAt_compact_test (particleBumpTest_smooth n V) (particleBumpTest_compact n V)
    (fun W hW => hs W (particleBumpTest_tsupport hW)) ht

end IsWeakKacSolution
end FengWangKac
