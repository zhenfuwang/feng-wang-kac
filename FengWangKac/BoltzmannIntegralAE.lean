import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Integration of the almost-everywhere derivative of a Lipschitz observable -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

variable {a b t d M R : ℝ} {u g : ℝ → ℝ}

open scoped NNReal
open intervalIntegral

theorem shifted_integral (hu : Continuous u) (a b : ℝ) :
    HasDerivAt (fun h => ∫ x in a..b, u (x+h)) (u b - u a) 0 := by
  have hp : ∀ y : ℝ, HasDerivAt (fun h => ∫ x in 0..y+h, u x) (u y) 0 := by
    intro y
    have hh : HasDerivAt (fun h : ℝ => y+h) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add y
    have hi := integral_hasDerivAt_right (hu.intervalIntegrable 0 (y+0))
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
    simpa only [Function.comp_def, mul_one, add_zero] using hi.comp 0 hh
  apply ((hp b).sub (hp a)).congr_of_eventuallyEq
  filter_upwards with h
  rw [integral_comp_add_right,Pi.sub_apply,integral_interval_sub_left (hu.intervalIntegrable 0 (b+h))
    (hu.intervalIntegrable 0 (a+h))]

theorem integral_derivative_global {K : ℝ≥0} (hab : a ≤ b) (hu : LipschitzWith K u)
    (hd : ∀ᵐ t ∂volume, t ∈ Ioo a b → HasDerivAt u (g t) t) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) = u b - u a := by
  have he : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt u (g t) t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hd] with t ht h using h ht
  have hm : AEStronglyMeasurable g (volume.restrict (Ioc a b)) :=
    (measurable_deriv u).aestronglyMeasurable.congr (he.mono fun _ h => h.deriv)
  have hc := hu.continuous
  have key := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun h t : ℝ => u (t+h)) (bound := fun _ => (K:ℝ)) (x₀ := (0:ℝ))
    zero_lt_one (Eventually.of_forall fun h => (hc.comp (continuous_id.add
      continuous_const)).aestronglyMeasurable)
    (by simpa using (hc.integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self)
    hm (by
      filter_upwards with t
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      simpa using hu.dist_le_mul (t+x) (t+y))
    (integrableOn_const (measure_Ioc_lt_top.ne)) (by
      filter_upwards [he] with t ht
      have hh : HasDerivAt (fun h : ℝ => t+h) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add t
      have ht' : HasDerivAt u (g t) (t+0) := by simpa
      simpa only [Function.comp_def,mul_one] using ht'.comp 0 hh)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr key.1,?_⟩
  rw [integral_of_le hab]
  have h := shifted_integral hc a b
  simp only [integral_of_le hab] at h
  exact key.2.unique h

theorem integral_derivative_ae {K : ℝ≥0} (hab : a ≤ b) (hu : LipschitzOnWith K u (Icc a b))
    (hd : ∀ᵐ t ∂volume, t ∈ Ioo a b → HasDerivAt u (g t) t) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) = u b - u a := by
  let U := fun x => u (projIcc a b hab x)
  have hs : ∀ x ∈ Icc a b, U x = u x := by
    intro x hx
    simp [U,projIcc_of_mem hab hx]
  have hl : LipschitzWith K U := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (hu.dist_le_mul _ (projIcc a b hab x).property _ (projIcc a b hab y).property).trans ?_
    exact mul_le_mul_of_nonneg_left
      (by simpa using (LipschitzWith.projIcc hab).dist_le_mul x y) K.coe_nonneg
  rw [← hs b (right_mem_Icc.mpr hab),← hs a (left_mem_Icc.mpr hab)]
  apply integral_derivative_global hab hl
  filter_upwards [hd] with t ht he
  apply (ht he).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds he.1 he.2] with x hx using hs x hx

end FengWangKac.Boltzmann
