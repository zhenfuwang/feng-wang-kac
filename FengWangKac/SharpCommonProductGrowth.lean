import FengWangKac.SharpCommonProduct
import FengWangKac.SharpCommonLogGrowth

/-!
# Gaussian decay of the translated initial derivatives and their costs

For fixed particle count and radius, exponential growth in the sum of
velocity brackets is absorbed by half of the product's Gaussian decay.
The constants here are only used for existence and regularity.
-/

noncomputable section
open Real Finset
namespace FengWangKac.Sharp.Common
open HigherBernstein

variable {n : ℕ} {l L G H : ℝ} {f : Velocity → ℝ}

def height (V : Configuration n) := ∑ i, bracket (V i)

theorem height_one (hn : 1 ≤ n) (V : Configuration n) : 1 ≤ height V := by
  let i : Fin n := ⟨0,hn⟩
  exact (bracket_ge_one (V i)).trans
    (single_le_sum (f := fun j => bracket (V j)) (fun _ _ => (bracket_pos _).le) (mem_univ i))

theorem Datum.product_growth (d : Datum G H) (hn : 1 ≤ n) (I : Word) :
    ∃ A > (0:ℝ), ∀ V : Configuration n,
      |joint I (tensorDensity d.ref) V / tensorDensity d.ref V| ≤ exp (A * height V) := by
  have hp := tensorDensity_pos (N := n) d.positive
  by_cases hi : I = []
  · subst I
    refine ⟨1,zero_lt_one,fun V => ?_⟩
    rw [joint_nil,div_self (hp V).ne',abs_one,one_mul]
    exact one_le_exp (zero_le_one.trans (height_one hn V))
  have hu := growth_calculus (h := fun _ : Configuration n => d.h)
    (fun _ => d.small) (fun _ => d.large) (height_one hn)
  have hlog (J : Word) (hj : 0 < J.length) :
      Growth (fun _ : Configuration n => d.h) height (J.length-2)
        (logarithmic (vary (tensorDensity d.ref)) (fun _ => 0) J) := by
    obtain ⟨A,hA,ha⟩ := Datum.log_growth G H J hj
    refine growth_of_le (height_one hn) n A fun V => ?_
    rw [logarithmic_product d.smooth d.positive]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
      (pow_nonneg d.small.le _)).trans ?_
    rw [Finset.mul_sum]
    refine (sum_le_sum (g := fun _ => exp (A * height V)) fun i _ => ?_).trans_eq (by simp)
    refine (ha d _).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hA.le))
    exact single_le_sum (f := fun j => bracket (V j)) (fun _ _ => (bracket_pos _).le) (mem_univ i)
  have hv := hu.to_density 2 (f := vary (tensorDensity d.ref)) (z := fun _ => 0)
    (fun V w => hp _) (vary_smooth (product_smooth d.smooth)) hlog I (List.length_pos_of_ne_nil hi)
  obtain ⟨A,_,ha⟩ := hv
  suffices Growth (fun _ => d.h) (height (n := n)) 0
      (fun V => joint I (tensorDensity d.ref) V / tensorDensity d.ref V) by
    simpa only [Growth,pow_zero,one_mul] using this
  refine growth_of_le (height_one hn) (d.h ^ (I.length-2))⁻¹ A fun V => ?_
  have hh := d.small
  rw [pow_zero,one_mul,le_inv_mul_iff₀ (by positivity)]
  simpa only [normalized_product] using ha V

theorem major_of_exp (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) {U : Configuration n → ℝ} (A : ℝ)
    (hu : ∀ V, |U V| ≤ exp (A * height V) * tensorDensity f V) : GaussMajor U := by
  let B := L * exp (l/2 + A^2/(2*l))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨_,half_pos hl,B^n,by positivity,fun V => (hu V).trans ?_⟩
  unfold height bell tensorDensity
  rw [mul_sum,exp_sum,← prod_mul_distrib]
  refine (prod_le_prod (g := fun i => B * exp (-(l/2) * ‖V i‖^2))
    (fun _ _ => mul_nonneg (exp_pos _).le (hf.pos _).le)
    (fun i _ => weighted_gaussian hl hL hf hc A (V i))).trans_eq ?_
  simp [prod_mul_distrib]

theorem Datum.cost_major (d : Datum G H) (hl : 0 < l) (hL : 0 < L)
    (hf : GaussianProfile l L d.ref) (hn : 1 ≤ n) (I : Word) {r : ℝ} (hr : 0 < r) :
    GaussMajor (fun V : Configuration n =>
      |joint I (tensorDensity d.ref) V / tensorDensity d.ref V|^r * tensorDensity d.ref V) := by
  obtain ⟨A,_,ha⟩ := d.product_growth hn I
  refine major_of_exp hl hL hf d.smooth.continuous (r*A) fun V => ?_
  have hp := tensorDensity_pos d.positive V
  rw [abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [show r*A * height V = A * height V * r by ring,Real.exp_mul]
  exact Real.rpow_le_rpow (abs_nonneg _) (ha V) hr.le

end FengWangKac.Sharp.Common
