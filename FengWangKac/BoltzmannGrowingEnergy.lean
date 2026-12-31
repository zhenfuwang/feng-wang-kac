import FengWangKac.BoltzmannSampleBound

/-! # Pairs with a variable truncation level for squared increments -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Growing
open Sums Sharp Sharp.Rosenthal Sharp.Ghost Sample

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- A normalized nonnegative symmetric pair contribution. -/
structure UnitPair (H : α × α → ℝ) : Prop where
  measurable : Measurable H
  symmetric : ∀ x y, H (x,y) = H (y,x)
  range : ∀ p, H p ∈ Set.Icc (0:ℝ) 1

omit [IsProbabilityMeasure μ] in
theorem UnitPair.test (h : UnitPair H) : Rosenthal.Test H := by
  refine ⟨h.measurable,1,fun p => ?_⟩
  exact (abs_of_nonneg (h.range p).1).trans_le (h.range p).2

theorem UnitPair.drift (h : UnitPair H) (μ : Measure α) [IsProbabilityMeasure μ] (x : α) :
    Rosenthal.rowMean μ H x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun _ => (h.range _).1,?_⟩
  exact (integral_mono ((row h.test x).integ μ) (integrable_const (1:ℝ))
    (fun y => (h.range _).2)).trans_eq (by simp)

theorem UnitPair.centered (h : UnitPair H) (μ : Measure α) [IsProbabilityMeasure μ] :
    Centered μ (Rosenthal.center μ H) :=
  ⟨(center_test h.test μ).meas, center_symm h.symmetric μ, ae_of_all _ (center_zero h.test μ)⟩

def centeredCost (t : ℝ) :=
  Sample.slope⁻¹ * exp (-Sample.slope * (8*t)) * (2 * exp (1/2))

theorem UnitPair.fluctuation (h : UnitPair H) (μ : Measure α) [IsProbabilityMeasure μ]
    (hn : 2 ≤ n) (t : ℝ) :
    Expected (law μ n) (fun X => max (|stat n (Rosenthal.center μ H) X| - 8*t) 0)
      (centeredCost t) := by
  have hw : ExpWeight μ (fun _ => 2) 1 (exp 2) :=
    ⟨zero_lt_one,fun _ => zero_le_two,measurable_const,integrable_const _,by simp⟩
  have hh := h.centered μ
  have hb (x y) : |Rosenthal.center μ H (x,y)| ≤ 2 + 2 := by
    refine (center_bound h.test (fun p =>
      (abs_of_nonneg (h.range _).1).trans_le (h.range _).2) μ (x,y)).trans ?_
    norm_num
  obtain ⟨_,hi,he⟩ := additive hh hn hw hb
  exact exponential_tail hh.stat_meas.abs slope_pos ⟨hi,he⟩ _

theorem UnitPair.projected (h : UnitPair H) (he : Expected (μ.prod μ) H A) (n : ℕ) :
    Expected (law μ n) (fun X => max ((∑ i, Rosenthal.rowMean μ H (X i)) - 8*(n*A)) 0)
      (exp (-5*(n*A))) := by
  have hm : Measurable (Rosenthal.rowMean μ H) := (h.test.int μ).meas
  have hh : Expected μ (Rosenthal.rowMean μ H) A := by
    refine ⟨(h.test.int μ).integ μ,?_⟩
    unfold Rosenthal.rowMean
    rw [← integral_prod _ he.integrable]
    exact he.le
  have hg := projected_mgf hm (h.drift μ) hh n
  have ht : Measurable (fun X : Fin n → α => ∑ i, Rosenthal.rowMean μ H (X i)) := by fun_prop
  have hu := exponential_tail ht zero_lt_one (by simpa only [one_mul] using hg :
    Expected (law μ n) (fun X => exp (1 * ∑ i, Rosenthal.rowMean μ H (X i))) (exp (n * (3*A))))
    (8*(n*A))
  refine hu.trans (le_of_eq ?_)
  rw [inv_one,one_mul,← exp_add]
  congr 1
  ring

end Continuation.Fluctuation.Restart.Growing
end FengWangKac.Boltzmann
