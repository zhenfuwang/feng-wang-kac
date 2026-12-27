import FengWangKac.SharpDifferenceLocal
import FengWangKac.SharpFirstFourth

/-! # Uniform pointwise control from coordinate derivatives -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

def L4 (u : Velocity → ℝ) (A : ℝ) : Prop :=
  Integrable (fun v => ‖u v‖^4) ∧ (∫ v, ‖u v‖^4) ≤ A

theorem coordinate (u : Velocity → ℝ) (i : Fin 3) (v : Velocity) :
    gradient u v i = partialD [i] u v := by
  rw [HigherBernstein.cons,nil,← gradient_inner]
  simp [basis,EuclideanSpace.inner_single_right]

theorem norm_fourth (u : Velocity → ℝ) (v : Velocity) :
    ‖fderiv ℝ u v‖^4 ≤ 3 * ∑ i : Fin 3, ‖partialD [i] u v‖^4 := by
  have ht := First.fourth_coordinate (gradient u v)
  simp_rw [coordinate] at ht
  simpa only [gradient,LinearIsometryEquiv.norm_map,Real.norm_eq_abs,
    Even.pow_abs (by decide : Even 4)] using ht

theorem fourth_sup (A : ℝ) (R : Fin 3 → ℝ) :
    ∃ C > (0:ℝ), ∀ u : Velocity → ℝ, ContDiff ℝ 1 u → L4 u A →
      (∀ i, L4 (partialD [i] u) (R i)) → ∀ v, |u v| ≤ C := by
  obtain ⟨C,hC,hc⟩ := sup_estimate A (3 * ∑ i, R i)
  refine ⟨C,hC,fun u hs hu hd => ?_⟩
  have hi := (integrable_finset_sum univ fun i _ => (hd i).1).const_mul (3:ℝ)
  have hj : Integrable (fun v => ‖fderiv ℝ u v‖^4) := by
    refine hi.mono' ((hs.continuous_fderiv le_rfl).norm.pow 4).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖fderiv ℝ u v‖^4)]
    exact norm_fourth u v
  refine hc u hs hu.1 hu.2 hj ((integral_mono hj hi (norm_fourth u)).trans ?_)
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => (hd i).1)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (hd i).2) (by norm_num)

def root (s : Velocity → ℝ) (q : ℕ) (v : Velocity) :=
  exp (logDensity s v / (4*q))

theorem root_pos (s : Velocity → ℝ) (q : ℕ) (v : Velocity) : 0 < root s q v := exp_pos _

theorem root_pow (s : Velocity → ℝ) (hq : 0 < q) (v : Velocity) :
    root s q v ^ q = root s 1 v := by
  rw [root,root,← exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem root_fourth (hs : ∀ v, 0 < s v) (v : Velocity) : root s 1 v ^ 4 = s v := by
  rw [root,← exp_nat_mul]
  push_cast
  rw [mul_one,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact exp_log (hs v)

theorem root_smooth (hu : ContDiff ℝ ∞ s) (hp : ∀ v, 0 < s v) (q : ℕ) :
    ContDiff ℝ ∞ (root s q) :=
  ((hu.log (fun v => (hp v).ne')).div_const _).exp

end FengWangKac.Sharp.Difference
