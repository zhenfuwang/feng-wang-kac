import FengWangKac.SharpDualModes

/-! # Conditional bounds without the distance cutoff -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux

variable {l H : ℝ} {f : Velocity → ℝ} {φ : Velocity → Velocity}

theorem realizes_far (v w : Velocity) : ∃ N : ℕ, 0 < N ∧ singular v w = far N v w := by
  by_cases hv : v = w
  · exact ⟨1,by decide,by simp [far,singular,hv]⟩
  have hx : 0 < ‖v-w‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv)) _
  obtain ⟨N,hN⟩ := exists_nat_gt (1/‖v-w‖^2)
  have h : 0 < (N:ℝ) := lt_trans (by positivity) hN
  exact ⟨N,by exact_mod_cast h,(if_pos ((div_lt_iff₀ hx).mp hN).le).symm⟩

theorem singular_integral (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (v : Velocity) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (singular v) μ ∧ (∫ w, singular v w ∂μ) ≤ farCost l H 1 := by
  intro μ
  have hm : Measurable (singular v) := by
    unfold singular bracket
    fun_prop
  have hi := (fluxEnvelope_integrable (half_pos hl) v).const_mul (farFactor l H 1)
  have hb : ∀ᵐ w ∂volume, singular v w * f w ≤ farFactor l H 1 * fluxEnvelope (l/2) v w := by
    filter_upwards [hf.upper] with w hw
    obtain ⟨N,hN,he⟩ := realizes_far v w
    rw [he]
    simpa using far_pointwise hl hh hN (r := 1) zero_lt_one v w (hf.pos w).le hw
  constructor
  · change Integrable _ (weighted volume f)
    rw [integrable_weighted hf.toPositiveDensity.integrable (ae_of_all _ fun w => (hf.pos w).le)]
    refine hi.mono' (hf.toPositiveDensity.integrable.aestronglyMeasurable.mul
      hm.aestronglyMeasurable) ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_of_nonneg (mul_nonneg (hf.pos w).le (singular_nonneg _ _)),mul_comm]
    exact hw
  · refine (density_comparison hf hm (singular_nonneg v) hi hb).trans_eq ?_
    rw [integral_const_mul,integral_fluxEnvelope (half_pos hl),farCost]

theorem lifted_square (φ : Velocity → Velocity) (x y : Velocity) :
    ‖lifted φ (x,y)‖^2 ≤ 2 * (cost φ x + cost φ y) * singular y x := by
  rw [lifted_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  have hx := coulomb_dual (u := x) (v := y) (w := x) (Or.inr rfl) (φ x)
  have hy := coulomb_dual (u := y) (v := y) (w := x) (Or.inl rfl) (φ y)
  rw [← raiseDual_sq] at hx hy
  unfold cost
  nlinarith only [hx,hy,sq_nonneg (‖raiseDual y (coulomb (y-x) (φ y))‖ -
    ‖raiseDual y (coulomb (y-x) (φ x))‖)]

theorem row_square (hl : 0 < l) (hh : 0 < H) (hf : GaussianProfile l H f)
    (hφ : Measurable φ) (hi : Integrable (cost φ) (hf.toPositiveDensity.law : Measure Velocity))
    (y : Velocity) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Integrable (fun x => lifted φ (x,y)) μ ∧
    (∫ x, ‖lifted φ (x,y)‖ ∂μ)^2 ≤
      2 * ((∫ x, cost φ x ∂μ) + cost φ y) * farCost l H 1 := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hm : Measurable (fun x : Velocity => (x,y)) := measurable_id.prodMk measurable_const
  have hu := (measurable_lifted hφ).comp hm
  obtain ⟨hj,hb⟩ := singular_integral hl hh hf y
  have ha := (hi.add'' (integrable_const (cost φ y))).const_mul (2:ℝ)
  have hn (x) : 0 ≤ 2 * (cost φ x + cost φ y) :=
    mul_nonneg zero_le_two (add_nonneg (metricSq_nonneg _ _) (metricSq_nonneg _ _))
  obtain ⟨it,ht⟩ := integral_cauchy_of_measurable ha hu.norm.aemeasurable hj
    (ae_of_all _ fun x => ⟨hn x,singular_nonneg _ _,lifted_square φ x y⟩)
  refine ⟨(integrable_norm_iff hu.aestronglyMeasurable).mp it,ht.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hb (integral_nonneg hn)).trans_eq ?_
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const]
  simp [μ]

end FengWangKac.Sharp.DualFlux
