import FengWangKac.SharpSkewWeak
import FengWangKac.SharpSkewRegularity
import FengWangKac.SharpSkewMoments

/-! # Polynomial bounds for the two integrals in the skew integration by parts -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Skew

variable {N : ℕ} {f g ψ : Velocity → ℝ} {φ : Velocity → Velocity}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {G H l L : ℝ} {μ : Measure Velocity}

theorem contraction_norm (φ : Velocity → Velocity) (v w a : Velocity) :
    ‖contraction φ v w a‖ ≤ (8+2*‖a‖)*‖φ v‖*bracket w := by
  have hd := (le_mul_of_one_le_left (norm_nonneg (divK v w))
    (one_le_pow₀ (bracket_ge_one v) (n := 3))).trans (norm_divK v w)
  have hk := (le_mul_of_one_le_left (norm_nonneg (K v w a))
    (one_le_pow₀ (bracket_ge_one v) (n := 2))).trans (norm_K v w a)
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hd hk)) (norm_nonneg _)).trans_eq (by ring))

theorem radial_norm (φ : Velocity → Velocity) (v w : Velocity) :
    ‖radial φ v w‖ ≤ 2 * ‖φ v‖ * bracket w := by
  rw [radial,test,inner_neg_right,norm_neg]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    ((norm_le_bracket v).trans (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ 0)))
      (norm_nonneg _)).trans ((norm_K v w (φ v)).trans_eq (by ring)))

theorem contraction_continuous (hc : Continuous φ) :
    Continuous (fun z : (Velocity × Velocity) × Velocity =>
      contraction φ z.1.1 z.1.2 z.2) :=
  (hc.comp (continuous_fst.comp continuous_fst)).inner
    ((divK_continuous.comp continuous_fst).add
      ((K_smooth.continuous.comp continuous_fst).clm_apply continuous_snd))

theorem radial_continuous (hc : Continuous φ) :
    Continuous (fun z : Velocity × Velocity => radial φ z.1 z.2) :=
  continuous_fst.inner (K_smooth.continuous.clm_apply (hc.comp continuous_fst)).neg

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {v w a : α → Velocity} {p : α → ℝ}

theorem contraction_integrable (hc : Continuous φ)
    (hm : Measurable v) (hw : Measurable w) (ha : AEMeasurable a ν)
    (hi : Integrable p ν)
    (hx : Integrable (fun z => ‖φ (v z)‖^4 * p z) ν)
    (hy : Integrable (fun z => bracket (w z)^4 * p z) ν)
    (hu : Integrable (fun z => ‖a z‖^2 * p z) ν) :
    Integrable (fun z => contraction φ (v z) (w z) (a z) * p z) ν := by
  have ht := (contraction_continuous hc).measurable.comp_aemeasurable
    ((hm.prodMk hw).aemeasurable.prodMk ha)
  refine weighted_bound (C := 9) (D := 1) hi hx hy hu
    ((ht.mul hi.aemeasurable).aestronglyMeasurable) ?_
  exact fun z => (contraction_norm _ _ _ _).trans (mixed_score _ _ _)

theorem radial_integrable (hc : Continuous φ) (hm : Measurable v) (hw : Measurable w)
    (hi : Integrable p ν)
    (hx : Integrable (fun z => ‖φ (v z)‖^4 * p z) ν)
    (hy : Integrable (fun z => bracket (w z)^4 * p z) ν) :
    Integrable (fun z => radial φ (v z) (w z) * p z) ν := by
  have ht := (radial_continuous hc).measurable.comp (hm.prodMk hw)
  refine pair_bound (C := 2) (D := 1) hi hx hy ht ?_
  intro z
  refine (radial_norm _ _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mixed_one _ _) zero_le_two

end FengWangKac.Sharp.Skew
