import FengWangKac.BoltzmannHSUwRecursion

/-! # Scalar and Hilbert moment estimates for the two sides of a random split -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
theorem one_step {z v : α → ℝ} (hr : 0 < r) (hw : 0 ≤ w)
    (hv : Test v) (hp : ∀ y, 0 ≤ v y) (hz : Test z) (h₀ : (∫ y, z y ∂μ) = 0)
    (hs : ∀ y, z y ^ 2 ≤ w * v y) :
    (∫ y, (w + 2 * z y + v y)^r ∂μ) ≤
      w^r + 4*(r:ℝ)^2 * (w^(r-1) * (∫ y, v y ∂μ)) + defect r * ∫ y, v y ^ r ∂μ := by
  have h₁ := ((((Test.const w).add ((Test.const 2).mul hz)).add hv).pow r).integ μ
  have h₂ := (hz.integ μ).const_mul (2 * r * w^(r-1))
  have h₃ := ((hv.integ μ).const_mul (w^(r-1))).const_mul (4*(r:ℝ)^2)
  have h₄ := ((hv.pow r).integ μ).const_mul (defect r)
  have h₅ := (integrable_const (w^r)).add'' h₂
  refine (integral_mono h₁ ((h₅.add'' h₃).add'' h₄)
    fun y => local_taylor hr hw (hp y) (hs y)).trans_eq ?_
  rw [integral_add (h₅.add'' h₃) h₄,integral_add h₅ h₃,integral_add (integrable_const _) h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,h₀]
  simp

theorem sum_moment (hm : 0 < m) (hr : 0 < r) (hf : Test f) (h₀ : (∫ y, f y ∂μ) = 0)
    (s : Finset (Fin m)) :
    (∫ X, (statistic f s X ^ 2)^r ∂law μ m) ≤
      leading r * ((m:ℝ) * ∫ y, f y ^ 2 ∂μ)^r + lower r * m * ∫ y, (f y ^ 2)^r ∂μ := by
  have hv := hf.pow 2
  refine recurse hr hm (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => pow_nonneg (sq_nonneg _) _)
    (fun t X => statistic f t X ^ 2) (fun t => (statistic_test hf t).pow 2)
    (fun _ _ => sq_nonneg _) (by simp [statistic]) ?_ s
  intro t i hi X
  simp_rw [statistic_insert f hi,add_sq,mul_assoc (2:ℝ)]
  exact one_step hr (sq_nonneg _) hv (fun _ => sq_nonneg _)
    ((Test.const (statistic f t X)).mul hf)
    (by rw [integral_const_mul,h₀,mul_zero]) (fun y => by rw [mul_pow])

theorem hilbert_moment (hm : 0 < m) (hr : 0 < r) (h : Test H)
    (hs : ∀ x y, H (x,y) = H (y,x)) (h₀ : ∀ x, (∫ y, H (x,y) ∂μ) = 0)
    (s : Finset (Fin m)) :
    (∫ X, square μ H s X ^ r ∂law μ m) ≤
      leading r * ((m:ℝ) * variance μ H)^r + lower r * m * ∫ y, rowVariance μ H y ^ r ∂μ := by
  have hv := rowVariance_test h μ
  have hn (t : Finset (Fin m)) (X : Fin m → α) : 0 ≤ square μ H t X :=
    integral_nonneg fun _ => sq_nonneg _
  refine recurse hr hm (variance_nonneg μ H)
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
  refine one_step hr (hn t X) hv (rowVariance_nonneg μ H) (cross_test h ht μ)
    (cross_zero h ht h₀) ?_
  intro y
  rw [← hrow]
  exact cross_le ht (column h y) μ

end FengWangKac.Boltzmann.Continuation.Fluctuation
