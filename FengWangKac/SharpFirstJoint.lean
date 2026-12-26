import FengWangKac.SharpFirstSpatial
import FengWangKac.SharpTailPath
import FengWangKac.SharpCommon

/-! # Joint spatial regularity of both densities through time zero -/

noncomputable section
open Real MeasureTheory Set
open scoped ContDiff
namespace FengWangKac.Sharp.First
open HigherBernstein

variable {l L G H h : ℝ} {u : ℝ → Velocity → ℝ}

theorem smoothed_spatial (d : Reference l L G H u)
    (hc : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ)) (hh : 0 < h) (k : ℕ) :
    Spatial k (fun t => Sharp.smooth h (u t)) := by
  refine ⟨fun _ ht => smooth_contDiff (d.diff _ ht).continuous hh,fun I _ => ?_⟩
  let K := partialD I kernel
  let X (z : ℝ × Velocity) (y : Velocity) := K y * u z.1 (z.2 - h • y)
  have hK : Continuous K := (HigherBernstein.smooth kernel_smooth I).continuous
  have hk : HasCompactSupport K := Common.kernel_compact_partial I
  have hi := (hK.integrable_of_hasCompactSupport (μ := volume) hk).norm.mul_const L
  have hu : ContinuousOn (fun z => ∫ y, X z y) (Ici 0 ×ˢ univ) := by
    refine continuousOn_of_dominated (F := X) (fun z hz =>
      (Common.average_int hK hk (d.diff _ hz.1).continuous h z.2).aestronglyMeasurable) ?_ hi ?_
    · intro z hz
      filter_upwards with y
      rw [show X z y = K y * u z.1 (z.2 - h • y) from rfl,norm_mul,
        Real.norm_of_nonneg ((d.profile _ hz.1).pos _).le]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine ((d.profile _ hz.1).pointwise_bounds (d.diff _ hz.1).continuous _).2.trans ?_
      exact mul_le_of_le_one_right d.upper.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.lower.le) (sq_nonneg _)))
    · filter_upwards with y
      have hp : Continuous (fun z : ℝ × Velocity => (z.1,z.2 - h • y)) := by fun_prop
      exact continuousOn_const.mul (hc.comp hp.continuousOn (fun z hz => ⟨hz.1,mem_univ _⟩))
  refine ((continuousOn_const (c := h⁻¹ ^ I.length)).mul hu).congr ?_
  intro z hz
  exact congrFun (Common.smooth_partial (d.diff _ hz.1).continuous hh I) z.2

theorem spatial_of_regular {n : ℕ} {hn : 1 ≤ n} {P : ℝ → Configuration n → ℝ}
    {g : ℝ → Velocity → ℝ} (h : FirstRegular hn P g) (k : ℕ) : Spatial k g :=
  ⟨h.smooth,fun I _ => h.cont I⟩

end FengWangKac.Sharp.First
