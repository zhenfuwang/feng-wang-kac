import FengWangKac.BoltzmannSampleProjection
import FengWangKac.BoltzmannSampleTail

/-! # Separating the centered and one-site terms of a bounded square -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Sample
open Sums Sharp Sharp.Rosenthal Sharp.Ghost

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]


def slope := additiveScale 1 (exp 2)

def clipped (n : ℕ) (H : α × α → ℝ) (p : α × α) := min (H p ^ 2 / √(n:ℝ)) 1

def drift (μ : Measure α) (n : ℕ) (H : α × α → ℝ) := Rosenthal.rowMean μ (clipped n H)

def noise (μ : Measure α) (n : ℕ) (H : α × α → ℝ) :=
  Rosenthal.center μ (clipped n H)

theorem slope_pos : 0 < slope := additiveScale_pos zero_lt_one (exp_pos _).le

omit [MeasurableSpace α] in
theorem clipped_range (n : ℕ) (H : α × α → ℝ) (p : α × α) :
    clipped n H p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩

omit [IsProbabilityMeasure μ] in
theorem clipped_test (hc : Centered μ H) (n : ℕ) : Rosenthal.Test (clipped n H) := by
  refine ⟨((hc.measurable.pow_const 2).div_const _).inf measurable_const,1,fun p => ?_⟩
  exact (abs_of_nonneg (clipped_range n H p).1).trans_le (clipped_range n H p).2

theorem drift_range (hc : Centered μ H) (n : ℕ) (x : α) :
    drift μ n H x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun _ => (clipped_range _ _ _).1,?_⟩
  exact (integral_mono ((row (clipped_test hc n) x).integ μ) (integrable_const (1:ℝ))
    (fun y => (clipped_range _ _ _).2)).trans_eq (by simp)

theorem drift_mean (hc : Centered μ H) (n : ℕ)
    (he : Expected (μ.prod μ) (fun p => H p ^ 2) 1) :
    Expected μ (drift μ n H) (√(n:ℝ))⁻¹ := by
  have ht := clipped_test hc n
  refine ⟨(ht.int μ).integ μ,?_⟩
  unfold drift Rosenthal.rowMean
  rw [← integral_prod _ (ht.integ _)]
  refine (integral_mono (ht.integ _) (he.integrable.div_const (√(n:ℝ))) (fun p =>
    min_le_left _ _)).trans ?_
  rw [integral_div,← one_div]
  exact div_le_div_of_nonneg_right he.le (by positivity)

theorem centered_noise (hc : Centered μ H) (n : ℕ) : Centered μ (noise μ n H) := by
  have ht := clipped_test hc n
  refine ⟨(center_test ht μ).meas,center_symm ?_ μ,ae_of_all _ (center_zero ht μ)⟩
  intro x y
  simp only [clipped,hc.symmetry x y]

theorem noise_tail (hc : Centered μ H) (hn : 2 ≤ n) :
    Expected (law μ n) (fun X => max (|stat n (noise μ n H) X| - 8*√(n:ℝ)) 0)
      (slope⁻¹ * exp (-slope*(8*√(n:ℝ))) * (2 * exp (1/2))) := by
  have hw : ExpWeight μ (fun _ => 2) 1 (exp 2) :=
    ⟨zero_lt_one,fun _ => zero_le_two,measurable_const,integrable_const _,by simp⟩
  have hh := centered_noise hc n
  have hb (x y) : |noise μ n H (x,y)| ≤ 2 + 2 := by
    refine (center_bound (clipped_test hc n) (fun p =>
      (abs_of_nonneg (clipped_range _ _ _).1).trans_le (clipped_range _ _ _).2) μ (x,y)).trans ?_
    norm_num
  obtain ⟨_,hi,he⟩ := additive hh hn hw hb
  exact exponential_tail hh.stat_meas.abs slope_pos ⟨hi,he⟩ _

theorem clipped_sum (hc : Centered μ H) (hn : 2 ≤ n) (X : Fin n → α) :
    Sums.pairSum (clipped n H) X ≤
      n * (|stat n (noise μ n H) X| + ∑ i, drift μ n H (X i)) := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hm : 0 ≤ ∫ p, clipped n H p ∂μ.prod μ :=
    integral_nonneg fun _ => (clipped_range _ _ _).1
  have ht (i j : Fin n) (_ : i < j) : clipped n H (X i,X j) ≤
      noise μ n H (X i,X j) + (drift μ n H (X i) + drift μ n H (X j)) := by
    unfold noise drift Rosenthal.center
    dsimp
    linarith only [hm]
  refine (pairs_mono ht).trans ?_
  rw [Sums.pairs_add,pair_projection]
  change Sums.pairSum (noise μ n H) X + _ ≤ _
  have he : ((n:ℝ)-1)*stat n (noise μ n H) X = Sums.pairSum (noise μ n H) X :=
    mul_inv_cancel_left₀ hp.ne' _
  rw [← he,← mul_add]
  have hd : 0 ≤ ∑ i, drift μ n H (X i) :=
    sum_nonneg fun i _ => (drift_range hc n _).1
  exact (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) le_rfl) hp.le).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))

end Continuation.Fluctuation.Restart.Sample
end FengWangKac.Boltzmann
