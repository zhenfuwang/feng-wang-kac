import FengWangKac.SharpDualTwistBlock

/-! # A uniform weighted estimate with any independent reserve multiplier -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {k : ℕ} {μ : Measure Velocity} {d : Layout N n k}


variable {Z : Configuration k → ℝ}

theorem Frame.weighted_block (h : Frame l L G H p M r f P R A)
    (t : Observable P f g φ D) (d : Layout N n k) (hn : 0 < n)
    (hz : Measurable Z)
    (hb : Moment (law (h.profile.toPositiveDensity.law : Measure Velocity) k) r
      (fun W => Z W^2) B) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    let T := weightedBlock d μ φ R (2-p) Z
    Integrable T (law μ N) ∧ (∫ V, T V ∂law μ N) ≤ 2 * skewCost l L G H r * B * D := by
  intro μ T
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (h.profile.toPositiveDensity.law : Measure Velocity))
  let b := skewCost l L G H r / n * B
  have hx : 0 ≤ b := mul_nonneg (div_nonneg
    (skewCost_nonneg h.lower h.upper G H h.order) (Nat.cast_nonneg _)) hb.scale
  let J (z : Triple Velocity n k) := twistBlock μ φ z.1 z.2.1 * Z z.2.2^2
  have hm : Measurable J := by
    have hu : Measurable (fun z : Triple Velocity n k => (z.1,z.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact ((twistBlock_meas (μ := μ) t.cont).comp hu).mul
      ((hz.comp (measurable_snd.comp measurable_snd)).pow_const _)
  have hi (X : Configuration n) : Moment ((law μ n).prod (law μ k)) r
      (fun y => J (X,y)) (b * statistic (cost φ) univ X) := by
    have hv := twistBlock_moment h.lower h.upper h.profile hn h.order h.flux t.cont X
    exact (hv.prod hb).enlarge (le_of_eq (by unfold b; ring))
  have hu := ((t.budget h).2.first_labels d).anchor_cost hx hm hi
    (sub_nonneg.mpr h.subquad) h.order h.match_order
  have hp := Layout.merge_law d μ
  rw [← hp.integrable_comp_emb (Layout.merge d).measurableEmbedding,← hp.integral_comp']
  simp only [Function.comp_def,T,weightedBlock_merge]
  refine ⟨hu.1,hu.2.trans_eq ?_⟩
  unfold b
  field_simp

end FengWangKac.Sharp.DualFlux
