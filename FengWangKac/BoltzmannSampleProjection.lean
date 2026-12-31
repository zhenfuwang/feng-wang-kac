import FengWangKac.BoltzmannSampleSwaps
import FengWangKac.BoltzmannAdditive

/-! # Exponential tails for the bounded projection of the truncated square -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology InnerProductSpace symmDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart.Sample
open Sums Sharp Sharp.Rosenthal Sharp.Ghost

variable {α : Type*} {n N k : ℕ} {H G : α × α → ℝ} {f : α → ℝ}
variable {i j : Fin n} {A B C K d r t s v w x y z a b : ℝ}

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]


theorem unit_mgf (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : Expected μ f A) :
    Expected μ (fun x => exp (f x)) (exp (3*A)) := by
  have hx (x) : exp (f x) ≤ 1 + 3*f x := by
    have hh := PairLimit.Comparison.exponential_loss zero_lt_one (hf x).1 (hf x).2
    rw [one_mul,one_mul,one_mul] at hh
    have hd : exp 1 ≤ 3 := by
      have hh := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
      have hv := pow_le_pow_left₀ (exp_pos _).le hh 8
      rw [← exp_nat_mul] at hv
      norm_num at hv
      linarith only [hv]
    linarith only [hh,mul_le_mul_of_nonneg_right hd (hf x).1]
  refine (((Expected.const μ 1).add (he.scale (by norm_num : (0:ℝ) ≤ 3))).mono
    hm.exp (fun _ => (exp_pos _).le) hx).trans ?_
  rw [add_comm]
  exact add_one_le_exp _

theorem projected_mgf (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (he : Expected μ f A) (n : ℕ) :
    Expected (law μ n) (fun X => exp (∑ i, f (X i))) (exp (n * (3*A))) := by
  have hi := unit_mgf hm hf he
  simp only [exp_sum]
  refine ⟨Integrable.fintype_prod (μ := fun _ => μ) (f := fun _ y => exp (f y))
    (fun _ => hi.integrable),?_⟩
  rw [law,integral_fintype_prod_eq_prod (fun _ y => exp (f y)),prod_const,card_univ,
    Fintype.card_fin,exp_nat_mul]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hi.le _

theorem tilt_cost (hd : 0 < d) (x y : ℝ) :
    max (x-y) 0 ≤ (d⁻¹ * exp (-d*y)) * exp (d*x) := by
  rw [mul_assoc,← exp_add,le_inv_mul_iff₀ hd,mul_max_of_nonneg _ _ hd.le,mul_zero]
  exact max_le (by linarith only [add_one_le_exp (-d*y+d*x)]) (exp_pos _).le

omit [IsProbabilityMeasure μ] in
theorem exponential_tail (hm : Measurable f) (hd : 0 < d)
    (he : Expected μ (fun x => exp (d * f x)) A) (y : ℝ) :
    Expected μ (fun x => max (f x-y) 0) (d⁻¹ * exp (-d*y) * A) := by
  exact (he.scale (by positivity : 0 ≤ d⁻¹ * exp (-d*y))).mono
    ((hm.sub_const _).sup measurable_const) (fun _ => le_max_right _ _) (fun x => tilt_cost hd _ _)

theorem projected_tail (hm : Measurable f) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 < n) (he : Expected μ f (√(n:ℝ))⁻¹) :
    Expected (law μ n) (fun X => max ((∑ i, f (X i)) - 8*√(n:ℝ)) 0) (exp (-5*√(n:ℝ))) := by
  have hh := projected_mgf hm hf he n
  have ht : Measurable (fun X : Fin n → α => ∑ i, f (X i)) := by fun_prop
  have hu := exponential_tail ht zero_lt_one (by simpa only [one_mul] using hh :
    Expected (law μ n) (fun X => exp (1 * ∑ i, f (X i))) (exp (n * (3*(√(n:ℝ))⁻¹))))
    (8*√(n:ℝ))
  refine hu.trans (le_of_eq ?_)
  have hp : 0 < √(n:ℝ) := by positivity
  rw [inv_one,one_mul,← exp_add]
  congr 1
  field_simp
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

end Continuation.Fluctuation.Restart.Sample
end FengWangKac.Boltzmann
