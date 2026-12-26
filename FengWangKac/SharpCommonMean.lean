import FengWangKac.SharpCommonMoment
import FengWangKac.SharpSmoothProductLaw
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Higher logarithmic derivatives summed over labels -/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Common

variable {n : ℕ} {f g : Velocity → ℝ} {r h A : ℝ}

theorem label_integral (hf : PositiveDensity f) (i : Fin n)
    (hg : Integrable (fun v => g v * f v)) :
    Integrable (fun V : Configuration n => g (V i) * tensorDensity f V) ∧
    (∫ V : Configuration n, g (V i) * tensorDensity f V) = ∫ v, g v * f v := by
  let a := fun j : Fin n => fun v => if j=i then g v * f v else f v
  have he : (fun V : Configuration n => g (V i) * tensorDensity f V) =
      fun V => ∏ j, a j (V j) := by
    funext V
    have hx : g (V i) = ∏ j, if j=i then g (V j) else 1 := by simp
    rw [hx,tensorDensity,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by simp [a,ite_mul]
  have hi (j : Fin n) : Integrable (a j) := by
    by_cases hj : j=i
    · simpa [a,hj] using hg
    simpa [a,hj] using hf.integrable
  rw [he,integral_fintype_prod_volume_eq_prod a]
  refine ⟨Integrable.fintype_prod (μ := fun _ : Fin n => volume) (f := a) hi,?_⟩
  have hv (j : Fin n) : (∫ v, a j v) = if j=i then (∫ v, g v * f v) else 1 := by
    by_cases hj : j=i <;> simp [a,hj,hf.mass]
  simp [hv]

theorem scaled_sum_le (hr : 1 < r) (hn : 1 ≤ n)
    (hb : (n:ℝ) * h^2 ≤ 1) (u : Fin n → ℝ) :
    |h^2 * ∑ i, u i|^r ≤ (n:ℝ)⁻¹ * ∑ i, |u i|^r := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hw : (∑ _i : Fin n, (n:ℝ)⁻¹) = 1 := by simp [hn'.ne']
  have he := (convexOn_rpow hr.le).map_sum_le (w := fun _ : Fin n => (n:ℝ)⁻¹)
    (p := fun i => |u i|) (fun _ _ => by positivity) hw (fun i _ => show 0 ≤ |u i| from abs_nonneg _)
  simp only [smul_eq_mul,← mul_sum] at he
  refine (Real.rpow_le_rpow (abs_nonneg _) ?_ (zero_lt_one.trans hr).le).trans he
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul (by rw [← one_div,le_div_iff₀ hn',mul_comm]; exact hb) (abs_sum_le_sum_abs _ _)
    (abs_nonneg _) (inv_nonneg.mpr hn'.le)

theorem scaled_sum (hf : PositiveDensity f) (hm : Measurable f) (hr : 1 < r)
    (hn : 1 ≤ n) (hb : (n:ℝ) * h^2 ≤ 1) (hu : Moment f g r A) :
    Moment (tensorDensity (N := n) f) (fun V => h^2 * ∑ i, g (V i)) r A := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let U := fun (i : Fin n) (V : Configuration n) => |g (V i)|^r * tensorDensity f V
  have hi (i : Fin n) : Integrable (U i) := (label_integral hf i hu.int).1
  have he (i : Fin n) : (∫ V, U i V) = ∫ v, |g v|^r * f v := (label_integral hf i hu.int).2
  have hm' : Measurable (tensorDensity (N := n) f) := by unfold tensorDensity; fun_prop
  have mg := hu.meas
  refine moment_of_le (by fun_prop) hm' (fun _ => (tensorDensity_pos hf.pos _).le)
    ((integrable_finset_sum univ fun i _ => hi i).const_mul (n:ℝ)⁻¹) ?_ ?_
  · rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)]
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn'.ne']
    exact hu.bound
  intro V
  unfold U
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (scaled_sum_le hr hn hb (fun i => g (V i)))
    (tensorDensity_pos hf.pos V).le

end FengWangKac.Sharp.Common
