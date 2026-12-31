import FengWangKac.BoltzmannHSLzMoment
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Uniform distribution of polar height on the two-sphere -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem polynomial_integral (p : Polynomial ℝ) :
    (∫ e, p.eval (height e) ∂surface) = 2*π * ∫ s in Icc (0:ℝ) 2, p.eval s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (f := fun e => p.eval (height e)) (g := fun e => q.eval (height e))
      (compact_int (p.continuous.comp height_cont))
      (compact_int (q.continuous.comp height_cont)),
      integral_add (p.continuous.integrableOn_Icc) (q.continuous.integrableOn_Icc),hp,hq,mul_add]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul,moment,integral_const_mul,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),integral_pow,
      zero_pow (Nat.succ_ne_zero _)]
    ring

theorem continuous_integral {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ e, g (height e) ∂surface) = 2*π * ∫ s in Icc (0:ℝ) 2, g s := by
  by_contra h
  let δ := |(∫ e, g (height e) ∂surface) - 2*π * ∫ s in Icc (0:ℝ) 2, g s|
  have hd : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr h)
  let ε := δ/(16*π)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 2 g hg.continuousOn ε
    (by unfold ε; positivity)
  have h₁ : ‖∫ e, p.eval (height e) - g (height e) ∂surface‖ ≤ ε * surface.real univ :=
    norm_integral_le_of_norm_le_const <| ae_of_all _ fun e => by
      simpa [Real.norm_eq_abs] using (hp _ (height_mem e)).le
  have h₂ : ‖∫ s in Icc (0:ℝ) 2, p.eval s - g s‖ ≤ ε *
      (volume.restrict (Icc (0:ℝ) 2)).real univ :=
    norm_integral_le_of_norm_le_const <| (ae_restrict_mem measurableSet_Icc).mono fun s hs => by
      simpa [Real.norm_eq_abs] using (hp _ hs).le
  rw [integral_sub (f := fun e => p.eval (height e)) (g := fun e => g (height e))
    (compact_int (p.continuous.comp height_cont))
    (compact_int (hg.comp height_cont)),surface_mass,Real.norm_eq_abs,abs_le] at h₁
  rw [integral_sub p.continuous.integrableOn_Icc hg.integrableOn_Icc,
    Real.norm_eq_abs,abs_le,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal (by norm_num)] at h₂
  have hδ : δ ≤ ε * (8*π) := by
    unfold δ
    rw [abs_le]
    constructor <;> linarith only [h₁,polynomial_integral p,
      mul_le_mul_of_nonneg_left h₂.1 pi_pos.le,mul_le_mul_of_nonneg_left h₂.2 pi_pos.le]
  have he : ε * (8*π) = δ/2 := by unfold ε; field_simp; norm_num
  linarith

/-- Archimedes' area identity for the pushforward of surface by height. -/
theorem height_map :
    surface.map height = ENNReal.ofReal (2*π) • volume.restrict (Icc (0:ℝ) 2) := by
  haveI : IsFiniteMeasure (ENNReal.ofReal (2*π) • volume.restrict (Icc (0:ℝ) 2)) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map height_cont.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  exact continuous_integral g.continuous

end Fisher.LocalCap
end FengWangKac.Boltzmann
