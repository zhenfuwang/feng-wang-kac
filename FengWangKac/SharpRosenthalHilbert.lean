import FengWangKac.SharpRosenthalCross

/-!
# Rosenthal's estimate in L² for bounded kernel sections
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r : ℕ}

def path (H : α × α → ℝ) (s : Finset (Fin m)) (X : Fin m → α) (x : α) :=
  statistic (fun y => H (x,y)) s X

def square (μ : Measure α) (H : α × α → ℝ) (s : Finset (Fin m)) (X : Fin m → α) :=
  ∫ x, path H s X x ^ 2 ∂μ

theorem path_joint (h : Test H) (s : Finset (Fin m)) :
    Test (fun z : (Fin m → α) × α => path H s z.1 z.2) :=
  Test.sum s (u := fun i (z : (Fin m → α) × α) => H (z.2,z.1 i))
    fun i => h.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))

theorem path_test (h : Test H) (s : Finset (Fin m)) (X : Fin m → α) :
    Test (path H s X) := (path_joint h s).comp (measurable_prodMk_left (x := X))

theorem square_test (h : Test H) (μ : Measure α) [IsProbabilityMeasure μ] (s : Finset (Fin m)) :
    Test (square μ H s) := ((path_joint h s).pow 2).int μ

theorem path_zero (h : Test H) (hs : ∀ x y, H (x,y) = H (y,x))
    (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0) (s : Finset (Fin m)) (X : Fin m → α) :
    (∫ x, path H s X x ∂μ) = 0 := by
  unfold path statistic
  rw [integral_finset_sum _ fun i _ => (column h (X i)).integ μ]
  exact sum_eq_zero fun i _ => (integral_congr_ae (ae_of_all _ fun x => hs x (X i))).trans (h₀ _)

theorem hilbert (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0)
    (s : Finset (Fin m)) :
    (∫ X, square μ H s X ^ r ∂law μ m) ≤
      momentScale r * (((m:ℝ) * variance μ H)^r + m * ∫ y, rowVariance μ H y ^ r ∂μ) := by
  have hv := rowVariance_test h μ
  have hn (t : Finset (Fin m)) (X : Fin m → α) : 0 ≤ square μ H t X :=
    integral_nonneg fun _ => sq_nonneg _
  refine recursion hr hm (jump_pos r).le (variance_nonneg μ H)
    (integral_nonneg fun y => pow_nonneg (rowVariance_nonneg μ H y) r)
    (square μ H) (square_test h μ) hn (by simp [square,path,statistic]) ?_ s
  intro t i hi X
  have ht := path_test h t X
  have hrow (y) : (∫ x, H (x,y) ^ 2 ∂μ) = rowVariance μ H y :=
    integral_congr_ae (ae_of_all _ fun x => congrArg (· ^ 2) (hs x y))
  have he (y) : square μ H (insert i t) (Function.update X i y) =
      square μ H t X + 2 * cross μ H (path H t X) y + rowVariance μ H y := by
    have hpath (x) : path H (insert i t) (Function.update X i y) x =
        path H t X x + H (x,y) := statistic_insert _ hi X y
    unfold square
    simp_rw [hpath]
    rw [square_integral ht (column h y),hrow]
    rfl
  simp_rw [he]
  refine conditional_step hr (hn t X) hv (rowVariance_nonneg μ H) (cross_test h ht μ)
    (cross_zero h ht h₀) ?_
  intro y
  rw [← hrow]
  exact cross_le ht (column h y) μ

theorem scalar_sections (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0) (s : Finset (Fin m)) :
    (∫ X, ∫ x, (path H s X x ^ 2)^r ∂μ ∂law μ m) ≤
      momentScale r * ((m:ℝ)^r * (∫ x, rowVariance μ H x ^ r ∂μ) +
        m * ∫ x, ∫ y, (H (x,y)^2)^r ∂μ ∂μ) := by
  have ht := (((path_joint h s).pow 2).pow r).integ ((law μ m).prod μ)
  have hv := ((rowVariance_test h μ).pow r).integ μ
  have hj := ((((h.pow 2).pow r).int μ).integ μ)
  rw [integral_integral_swap ht]
  refine le_trans (integral_mono ht.integral_prod_right
    (((hv.const_mul ((m:ℝ)^r)).add'' (hj.const_mul m)).const_mul (momentScale r)) ?_) ?_
  · intro x
    have h₁ := scalar hm hr (row h x) (h₀ x) s
    rw [mul_pow] at h₁
    exact h₁
  rw [integral_const_mul,integral_add (hv.const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul]

end FengWangKac.Sharp.Rosenthal
