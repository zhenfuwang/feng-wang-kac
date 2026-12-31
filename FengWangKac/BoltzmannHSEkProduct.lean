import FengWangKac.BoltzmannFisherRegular
import FengWangKac.BoltzmannHSUcAngular
import FengWangKac.BoltzmannRelaxationSingular
import FengWangKac.BoltzmannAppendixRegularPath

/-! # Integrating absolute estimates with one uniform marginal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Temporal
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.ClassicalUpgrade

variable {v w z : Velocity} {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {B C D I K L M T a c A s t r γ ν₀ l Λ : ℝ}
variable {β : ℝ → ℝ} {b : Angular} {X : Spin}

section
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} [SFinite μ] [SFinite ν]

theorem joint {P : Y × Z → ℝ} {Q : Y → ℝ} (hm : Measurable P)
    (hp : ∀ x, 0 ≤ P x) (hq : Expected μ Q K)
    (h : ∀ᵐ y ∂μ, Expected ν (fun z => P (y,z)) (Q y)) :
    Expected (μ.prod ν) P K := by
  have he : ∀ᵐ y ∂μ, (∫ z, P (y,z) ∂ν) ≤ Q y := h.mono fun _ hy => hy.le
  have hi : Integrable P (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨h.mono (fun _ hy => hy.integrable),?_⟩
    refine hq.integrable.mono' hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    simp only [Real.norm_of_nonneg (hp _)]
    exact he.mono fun y hy =>
      (Real.norm_of_nonneg (integral_nonneg fun z => hp (y,z))).trans_le hy
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  exact (integral_mono_ae hi.integral_prod_left hq.integrable he).trans hq.le

theorem reverse {P : Y × Z → ℝ} (h : Expected (μ.prod ν) P K) :
    Expected (ν.prod μ) (fun x => P x.swap) K :=
  ⟨h.integrable.swap, (integral_prod_swap P).trans_le h.le⟩

theorem average_abs {P : Y × Z → ℝ} (h : Expected (μ.prod ν) (fun x => |P x|) K) :
    Expected ν (fun z => ∫ y, |P (y,z)| ∂μ) K :=
  ⟨h.integrable.integral_prod_right, (integral_prod_symm _ h.integrable).symm.trans_le h.le⟩

theorem interval {P : ℝ × Z → ℝ} (hm : Measurable P) (hp : ∀ x, 0 ≤ P x)
    (h : ∀ r ∈ uIcc s t, Expected ν (fun z => P (r,z)) K) :
    Expected ν (fun z => ∫ r in uIoc s t, P (r,z)) (K*|s-t|) := by
  have ha : Expected (volume.restrict (uIoc s t)) (fun _ => K) (K*|s-t|) := by
    refine ⟨integrableOn_const measure_Ioc_lt_top.ne, le_of_eq ?_⟩
    rw [setIntegral_const,uIoc,Real.volume_real_Ioc_of_le inf_le_sup,max_sub_min_eq_abs, smul_eq_mul, mul_comm,abs_sub_comm]
  have hi := joint hm hp ha ((ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
    h r (Ioc_subset_Icc_self hr))
  exact ⟨hi.integrable.integral_prod_right,
    (integral_prod_symm _ hi.integrable).symm.trans_le hi.le⟩

end

end Fisher.Temporal
end FengWangKac.Boltzmann
