import FengWangKac.SharpDualColumn
import FengWangKac.SharpDualPairs

/-! # A rectangular sum of doubly centered tests is a ghost deviation -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost Split

variable {N n m r : ℕ} {l L G H p M B D : ℝ} {f g : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A C F : Configuration N → Configuration N}
  {φ : Velocity → Velocity} {e : Split N n m} {q : Configuration n → AffineMode}

variable {μ : Measure Velocity} [IsProbabilityMeasure μ] {k : ℕ} {t : Velocity × Velocity → ℝ}

def rowFamily (μ : Measure Velocity) (t : Velocity × Velocity → ℝ)
    (z : Configuration n × Configuration k) :=
  repeated n (fun v => fluctuation μ t v z.1)

def scalarRows (μ : Measure Velocity) (t : Velocity × Velocity → ℝ)
    (V : Configuration N) (i j : Fin N) := Skew.center μ t (V i,V j)

theorem rowFamily_meas (ht : Measurable t) :
    StronglyMeasurable (fun z : Triple Velocity n k => value (rowFamily μ t z.2) z.1) := by
  refine Finset.stronglyMeasurable_fun_sum
    (f := fun i (z : Triple Velocity n k) => fluctuation μ t (z.1 i) z.2.1) univ fun i _ => ?_
  have hm : Measurable (fun z : Triple Velocity n k => (z.1 i,z.2.1)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  exact (fluctuation_meas (μ := μ) (n := n) ht.stronglyMeasurable).comp_measurable hm

theorem scalarRows_meas (ht : Measurable t) (e : Layout N n k) :
    Measurable (fun V => crossPairs e (scalarRows μ t V)) := by
  refine Measurable.div ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (Skew.measurable_center μ ht).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

theorem scalarRows_merge (e : Layout N n k)
    (hi : ∀ w, Integrable (fun v => Skew.row μ t (v,w)) μ) (z : Triple Velocity n k) :
    crossPairs e (scalarRows μ t (Layout.merge e z)) =
      deviation μ (rowFamily μ t) z.1 z.2 := by
  let u (v) := fluctuation μ t v z.2.1
  change _ = value (repeated n u) z.1 - ∫ X, value (repeated n u) X ∂law μ n
  have hu : Integrable u μ := fluctuation_column hi _
  rw [repeated_integral hu]
  have he : n • (∫ v, u v ∂μ) = ∑ _i : Fin n, ∫ v, u v ∂μ := by simp
  rw [he,value,← sum_sub_distrib]
  simp only [repeated,u,fluctuation_center hi,crossPairs,scalarRows,
    Layout.merge_first,Layout.merge_second,sum_div]

theorem rowFamily_sample (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hn : 0 < n) (hr : 0 < r) (h : FluxBounds f G H) (hc : Continuous φ)
    (X : Configuration n) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    Sample ((law μ n).prod (law μ k)) (rowFamily μ (Skew.remainder f φ))
      (fun _ v => skewCost l L G H r / n * cost φ v) r X := by
  intro μ i
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hu := skew_moment hl hL hf hn hr (remainder_measurable h hc).stronglyMeasurable
    (X i) (remainder_bound h φ (X i))
  exact hu.pull measurePreserving_fst

end FengWangKac.Sharp.DualFlux
