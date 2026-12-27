import FengWangKac.BoltzmannRationalDerivative
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Differentiation in time with the exceptional set chosen before velocity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace FengWangKac.Boltzmann

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
variable {u D : ℝ → α → ℝ} {a b : ℝ} {S : Set α}

theorem measurable_rational (hu : Measurable (Function.uncurry u))
    (hd : Measurable (Function.uncurry D)) :
    MeasurableSet {p : α × ℝ | RationalDerivative (fun r => u r p.1) (D p.2 p.1) p.2} := by
  apply measurableSet_tendsto_fun (l := rationalPunctured)
    (f := fun (q : ℚ) (p : α × ℝ) => (q:ℝ)⁻¹ * (u (p.2+q) p.1 - u p.2 p.1))
    (g := fun p => D p.2 p.1)
  · intro q
    exact measurable_const.mul ((hu.comp ((measurable_snd.add measurable_const).prodMk
      measurable_fst)).sub (hu.comp measurable_swap))
  exact hd.comp measurable_swap

theorem time_fubini (hab : a ≤ b) (hs : MeasurableSet S)
    (hu : Measurable (Function.uncurry u)) (hd : Measurable (Function.uncurry D))
    (hi : ∀ v ∈ S, IntervalIntegrable (fun r => D r v) volume a b)
    (hp : ∀ᵐ v ∂μ, v ∈ S → ∀ s ∈ Icc a b, u s v = u a v + ∫ r in a..s, D r v) :
    ∀ᵐ t ∂volume, t ∈ Ioo a b → ∀ᵐ v ∂μ, v ∈ S →
      HasDerivAt (fun r => u r v) (D t v) t := by
  have hm : MeasurableSet {p : α × ℝ | p.1 ∈ S → p.2 ∈ Ioo a b →
      RationalDerivative (fun r => u r p.1) (D p.2 p.1) p.2} := by
    simp only [imp_iff_not_or, setOf_or]
    exact (measurable_fst hs).compl.union
      ((measurable_snd measurableSet_Ioo).compl.union (measurable_rational hu hd))
  have hh : ∀ᵐ v ∂μ, ∀ᵐ t ∂volume, v ∈ S → t ∈ Ioo a b →
      RationalDerivative (fun r => u r v) (D t v) t := by
    filter_upwards [hp] with v hv
    by_cases hs' : v ∈ S
    · filter_upwards [(hi v hs').ae_hasDerivAt_integral] with t ht _ h
      apply rational_of_derivative
      have he := ht (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self h) a left_mem_uIcc
      apply (he.const_add (u a v)).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds h.1 h.2] with s hs'' using hv hs' s hs''
    exact Eventually.of_forall fun _ h => (hs' h).elim
  have hcomm := (Measure.ae_ae_comm (p := fun v t => v ∈ S → t ∈ Ioo a b →
    RationalDerivative (fun r => u r v) (D t v) t) hm).mp hh
  filter_upwards [hcomm] with t ht h
  filter_upwards [ht,hp] with v hv hv' hs'
  refine derivative_of_rational ?_ (hv hs' h)
  have hc := intervalIntegral.continuousOn_primitive_interval' (hi v hs') left_mem_uIcc
  rw [uIcc_of_le hab] at hc
  filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs''
  have hn := Icc_mem_nhds hs''.1 hs''.2
  apply (continuousAt_const.add (hc.continuousAt hn) : ContinuousAt
    (fun y => u a v + ∫ r in a..y, D r v) s).congr
  filter_upwards [hn] with y hy using (hv' hs' y hy).symm

end FengWangKac.Boltzmann
