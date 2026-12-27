import FengWangKac.BoltzmannSignLinear

/-! # A dimension-free Gaussian square bound by successive elimination of signs -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def nextScale (s v : ℝ) := s + 2*s^2*v

theorem square_step (x y : E) (t : ℝ) :
    (exp (t*‖x+y‖^2) + exp (t*‖x-y‖^2))/2 ≤
      exp (t*‖y‖^2) * exp (nextScale t (‖y‖^2) * ‖x‖^2) := by
  let a := t * (‖x‖^2 + ‖y‖^2)
  let b := 2*t*⟪x,y⟫_ℝ
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs,mul_pow] at he
  rw [show t*‖x+y‖^2 = a+b by rw [norm_add_sq_real]; unfold a b; ring,
    show t*‖x-y‖^2 = a-b by rw [norm_sub_sq_real]; unfold a b; ring,← exp_add]
  refine cosh_step.trans (exp_le_exp.mpr ?_)
  unfold a b nextScale
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)]

theorem scale_step (ht : 0 ≤ t) (ha : 0 ≤ a) (he : 4*t*(a+b) ≤ 1) :
    0 ≤ nextScale t a ∧ 4*nextScale t a*b ≤ 1 ∧
    t*a + 2*nextScale t a*b ≤ 2*t*(a+b) := by
  have h : 4*t*b ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ha) (by positivity)) he
  have hv := mul_le_mul_of_nonneg_right h (mul_nonneg ht ha)
  unfold nextScale
  exact ⟨by positivity,by linarith only [hv,he,mul_nonneg ht ha],by linarith only [hv]⟩

/-- No dimension factor and no cap on the number of summands. -/
theorem sign_square (u : Fin n → E) (I : Finset (Fin n)) (ht : 0 ≤ t)
    (he : 4*t*(∑ i ∈ I, ‖u i‖^2) ≤ 1) :
    avg (fun z => exp (t * ‖partialSum u I z‖^2)) ≤ exp (2*t * ∑ i ∈ I, ‖u i‖^2) := by
  induction I using Finset.induction_on generalizing t with
  | empty => simp [partialSum,avg_const]
  | @insert i I hi ih =>
    rw [sum_insert hi] at he ⊢
    obtain ⟨hp,hq,hr⟩ := scale_step ht (sq_nonneg _) he
    rw [avg_flip _ i]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ih hp hq) (exp_pos (t*‖u i‖^2)).le).trans
      (by rw [← exp_add]; exact exp_le_exp.mpr hr))
    rw [← avg_mul]
    apply avg_mono
    intro z
    have ha (w : Mask n) : partialSum u (insert i I) w = term u i w + partialSum u I w :=
      sum_insert hi
    rw [ha,ha,term_flip,partial_flip u hi,add_comm (term u i z),
      add_comm (-term u i z),← sub_eq_add_neg]
    simpa only [norm_term] using square_step (partialSum u I z) (term u i z) t

theorem sign_square_sum (u : Fin n → ℝ) (I : Finset (Fin n)) (ht : 0 ≤ t)
    (he : 4*t*(∑ i ∈ I, u i^2) ≤ 1) :
    avg (fun z => exp (t * (∑ i ∈ I, sign i z * u i)^2)) ≤ exp (2*t * ∑ i ∈ I, u i^2) := by
  simpa only [partial_eq,Real.norm_eq_abs,sq_abs] using sign_square u I ht
    (by simpa only [Real.norm_eq_abs,sq_abs] using he)

end FengWangKac.Boltzmann.Sums
