import FengWangKac.BoltzmannSignCut

/-! # A uniform exponential bound for zero-diagonal quadratic Rademacher forms -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}

theorem cut_average (H : Fin n → Fin n → ℝ) (hd : ∀ i, H i i = 0) (x : Mask n) :
    avg (fun I => 4 * bilinear (cut H I) x x) = bilinear H x x := by
  let G := fun z : Fin n × Fin n => H z.1 z.2 * sign z.1 x * sign z.2 x
  have he (I : Mask n) : bilinear (cut H I) x x = splitSum G I id := bilinear_cut H I x x
  simp_rw [he]
  change (∑ I ∈ cuts n, cutWeight n * (4 * splitSum G I id)) = _
  rw [cut_identity]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [G,id_eq,hd,zero_mul,add_zero]

theorem cut_jensen (H : Fin n → Fin n → ℝ) (hd : ∀ i, H i i = 0) (t : ℝ) :
    avg (fun x => exp (t * bilinear H x x)) ≤
    avg (fun I => avg (fun x => avg (fun y => exp ((4*t) * bilinear (cut H I) x y)))) := by
  have he (x : Mask n) :
      t * bilinear H x x = avg (fun I => (4*t) * bilinear (cut H I) x x) := by
    rw [avg_mul,← cut_average H hd x,avg_mul]
    ring
  simp_rw [he]
  refine (avg_mono fun x => exp_avg (fun I => (4*t) * bilinear (cut H I) x x)).trans_eq ?_
  rw [avg_comm]
  exact congrArg avg (funext fun I => cut_resample H I (fun z => exp ((4*t)*z)))

theorem sign_quadratic (H : Fin n → Fin n → ℝ) (hd : ∀ i, H i i = 0)
    (hb : 32*t^2*squareSum H ≤ 1) :
    avg (fun x => exp (t * bilinear H x x)) ≤ exp (16*t^2*squareSum H) := by
  refine (cut_jensen H hd t).trans (avg_le fun I => ?_)
  have he : (4*t)^2 * squareSum (cut H I) ≤ 16*t^2 * squareSum H := by
    rw [show (4*t)^2 = 16*t^2 by ring]
    exact mul_le_mul_of_nonneg_left (cut_le H I) (by positivity)
  exact (sign_bilinear (cut H I) (by linarith only [hb,he])).trans (exp_le_exp.mpr he)

theorem exp_abs_bound (x t : ℝ) :
    exp (t*|x|) ≤ exp (t*x) + exp (-t*x) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem sign_absolute (H : Fin n → Fin n → ℝ) (hd : ∀ i, H i i = 0)
    (hb : 32*t^2*squareSum H ≤ 1) :
    avg (fun x => exp (t * |bilinear H x x|)) ≤ 2 * exp (1/2) := by
  refine (avg_mono fun x => exp_abs_bound (bilinear H x x) t).trans ?_
  rw [avg_add,two_mul]
  have hp := sign_quadratic H hd hb
  have hm := sign_quadratic (t := -t) H hd (by rwa [neg_sq])
  rw [neg_sq] at hm
  have h : 16*t^2*squareSum H ≤ 1/2 := by linarith only [hb]
  exact add_le_add (hp.trans (exp_le_exp.mpr h)) (hm.trans (exp_le_exp.mpr h))

end FengWangKac.Boltzmann.Sums
