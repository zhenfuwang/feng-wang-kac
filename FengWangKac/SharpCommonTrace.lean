import FengWangKac.SharpTraceRenyi
import FengWangKac.SharpCommonRegularity

/-! # One-sided traces of all derivatives of a smoothed density -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

open HigherBernstein Common
namespace Common

variable {l L G H h p M T c r A B C : ℝ} {n : ℕ} {P : ℝ → Configuration n → ℝ}
variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {v : Velocity} {I : Word}

/-- Approximation by classical profiles at the same smoothing radius. -/
structure JetTrace (l L G H : ℝ) where
  f : ℝ → Velocity → ℝ
  h : ℝ
  small : 0 < h
  large : h ≤ 1
  profile : ∀ t, GaussianProfile l L (f t)
  smooth : ∀ t, ContDiff ℝ ∞ (f t)
  approx : ∀ t, 0 < t → ∃ d : Datum G H, d.h = h ∧ d.ref = f t
  jet : ∀ I v, Tendsto (fun t => partialD I (f t) v) (𝓝[>] 0) (𝓝 (partialD I (f 0) v))

theorem jet_time (d : PowerData l L G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0)) (hh : 0 < h) (I : Word) (v : Velocity) :
    ContinuousOn (fun t => partialD I (Sharp.smooth h (u t)) v) (Ici 0) := by
  have hk := (HigherBernstein.smooth kernel_smooth I).continuous
  have hK := kernel_compact_partial I
  have hi := hk.integrable_of_hasCompactSupport hK (μ := volume)
  have ha : ContinuousOn (fun t => average (partialD I kernel) h (u t) v) (Ici 0) := by
    refine continuousOn_of_dominated (F := fun t y => partialD I kernel y * u t (v - h • y))
      (fun t ht => (average_int hk hK (d.diff t ht).continuous h v).aestronglyMeasurable)
      ?_ (hi.norm.mul_const L) ?_
    · intro t ht
      filter_upwards with y
      rw [norm_mul,Real.norm_of_nonneg ((d.profile t ht).pos _).le]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine ((d.profile t ht).pointwise_bounds (d.diff t ht).continuous _).2.trans ?_
      exact mul_le_of_le_one_right d.upper.le
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.lower.le)
          (sq_nonneg _)))
    filter_upwards with y
    exact continuousOn_const.mul (hc _)
  refine ((continuousOn_const (c := h⁻¹ ^ I.length)).mul ha).congr (fun t ht => ?_)
  exact congrFun (smooth_partial (d.diff t ht).continuous hh I) v

theorem trace_exists (d : PowerData l L G H u)
    (hc : ∀ v, ContinuousOn (fun t => u t v) (Ici 0))
    (hh : 0 < h) (hh' : h ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ∃ x : JetTrace (lowerScale l L) (upperScale l L) G H,
      x.h = h ∧ x.f 0 = Sharp.smooth h (u s) := by
  let F (t : ℝ) := Sharp.smooth h (u (s + max t 0))
  have hn (t : ℝ) : 0 ≤ s + max t 0 := add_nonneg hs (le_max_right _ _)
  refine ⟨⟨F,h,hh,hh',fun t => d.averaged_profile hh hh' _ (hn t),
    fun t => smooth_contDiff (d.diff _ (hn t)).continuous hh,?_,?_⟩,rfl,by simp [F]⟩
  · intro t ht
    have hp : 0 < s + max t 0 := add_pos_of_nonneg_of_pos hs (ht.trans_le (le_max_left _ _))
    exact ⟨⟨_,d.diff _ (hn t),(d.profile _ (hn t)).pos,d.flux _ hp,h,hh,hh'⟩,rfl,rfl⟩
  intro I v
  have hcont : Continuous (fun t => partialD I (F t) v) :=
    (jet_time d hc hh I v).comp_continuous (by fun_prop : Continuous
      (fun t : ℝ => s + max t 0)) hn
  exact (hcont.tendsto _).mono_left nhdsWithin_le_nhds

end Common

end FengWangKac.Sharp
