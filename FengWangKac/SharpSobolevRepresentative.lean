import FengWangKac.SharpSobolevApproximation

/-! # Continuous representatives of weak logarithms by Lebesgue differentiation -/

noncomputable section
open MeasureTheory Filter Real Metric Set
open scoped ContDiff InnerProductSpace Topology
namespace FengWangKac.Sharp.Sobolev
open Bernstein

variable {L J K B R : ℝ} {n : ℕ} {u f g k : Velocity → ℝ}
  {x y z p q : Velocity}
variable {a : Velocity → Velocity} {b : Velocity → Velocity →L[ℝ] Velocity}

private theorem small (x : Velocity) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, dist y x ≤ 1 ∧ B * dist y x < ε := by
  have h : Continuous (fun y => B * dist y x) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  have he : B * dist x x < ε := by simpa using hε
  filter_upwards [closedBall_mem_nhds x zero_lt_one,
    (h.tendsto x).eventually (gt_mem_nhds he)] with y hy hy'
  exact ⟨mem_closedBall.mp hy,hy'⟩

theorem WeakLog.cauchy (h : WeakLog J K u a b)
    (hu : LocallyIntegrable u volume) (hJ : 0 ≤ J) (x : Velocity) :
    CauchySeq (fun n => convolve (kernel n) u x) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (Measure.dense_of_ae (ae_limit hu) x)
    _ (small x (2 * J * (2 * bracket x)) he)
  have hl : Tendsto (fun n => convolve (kernel n) u y) atTop (𝓝 (u y)) := hy'
  have hn (n) : dist (convolve (kernel n) u y) (convolve (kernel n) u x) < ε/3 :=
    (h.approximation_bound hu hJ n hy.1).trans_lt hy.2
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq _ he
  refine ⟨N,fun i hi j hj => ?_⟩
  refine lt_of_le_of_lt (dist_triangle _ (convolve (kernel i) u y) _) ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ (convolve (kernel j) u y) _)) ?_
  rw [dist_comm (convolve (kernel i) u x)]
  linarith only [hn i,hn j,hN i hi j hj]

theorem WeakLog.representative (h : WeakLog J K u a b)
    (hu : LocallyIntegrable u volume) (hJ : 0 ≤ J) :
    ∃ g, Continuous g ∧ g =ᵐ[volume] u ∧ WeakLog J K g a b := by
  choose g hg using fun x => cauchySeq_tendsto_of_complete (h.cauchy hu hJ x)
  have he : g =ᵐ[volume] u := by
    filter_upwards [ae_limit hu] with x hx using tendsto_nhds_unique (hg x) hx
  refine ⟨g,continuous_iff_continuousAt.mpr fun x => ?_,he,?_,h.second,h.grad,h.hess⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [small x (2 * J * (2 * bracket x)) hε] with y hy
    exact lt_of_le_of_lt (le_of_tendsto ((hg y).dist (hg x))
      (Eventually.of_forall fun n => h.approximation_bound hu hJ n hy.1)) hy.2
  · intro p
    refine ⟨(h.first p).1,fun ψ hψ hc => ?_⟩
    rw [← (h.first p).2 ψ hψ hc]
    exact integral_congr_ae (he.mono fun z hz => congrArg (D p ψ z * ·) hz)

end FengWangKac.Sharp.Sobolev
