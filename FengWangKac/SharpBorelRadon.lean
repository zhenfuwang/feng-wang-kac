import FengWangKac.SharpBorelStatic
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Recovery of the likelihood and the exact Kullback-Leibler integral -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

open InformationTheory
variable {P : Measure E} {R : E → ℝ}

theorem recover [IsProbabilityMeasure μ] (hr : Measurable R) (hn : 0 ≤ᵐ[μ] R)
    (he : P = weighted μ R) : (fun x => (P.rnDeriv μ x).toReal) =ᵐ[μ] R := by
  rw [he]
  filter_upwards [Measure.rnDeriv_withDensity μ hr.ennreal_ofReal,hn] with x hx hx'
  exact (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal hx')

theorem divergence [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hr : Measurable R) (hn : 0 ≤ᵐ[μ] R) (hi : Integrable R μ)
    (hj : Integrable (fun x => R x * log (R x)) μ) (he : P = weighted μ R) :
    klDiv P μ ≠ ∞ ∧ (klDiv P μ).toReal = ∫ x, R x * log (R x) ∂μ := by
  have ha : P ≪ μ := by rw [he]; exact withDensity_absolutelyContinuous _ _
  have he' : llr P μ =ᵐ[P] fun x => log (R x) :=
    ha.ae_le ((recover hr hn he).mono fun _ hx => congrArg log hx)
  have hlog : Integrable (fun x => log (R x)) P := by
    rw [he,integrable_weighted hi hn]
    exact hj
  refine ⟨klDiv_ne_top_iff.mpr ⟨ha,hlog.congr he'.symm⟩,?_⟩
  rw [toReal_klDiv_of_measure_eq ha (by simp),integral_congr_ae he',he,integral_weighted hi hn]

theorem mass [IsProbabilityMeasure P] (hr : Measurable R) (hn : 0 ≤ᵐ[μ] R)
    (he : P = weighted μ R) : Integrable R μ ∧ (∫ x, R x ∂μ) = 1 := by
  have h : (∫⁻ x, ENNReal.ofReal (R x) ∂μ) = 1 := by
    have hu := measure_univ (μ := P)
    rwa [he,weighted,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hu
  have hi : Integrable R μ := by
    refine ⟨hr.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn,h]
    exact ENNReal.one_lt_top
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hr.aestronglyMeasurable,h,ENNReal.toReal_one]

end FengWangKac.Sharp.Borel
