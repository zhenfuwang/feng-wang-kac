import FengWangKac.SharpRosenthalChange
import FengWangKac.SharpPairData

/-!
# Exchangeable correlation at the pair scale

Use the centered moment inequality and Hölder with the dual power of
the likelihood. Replacing the count of ordered pairs by its square
costs a factor at most two.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp
open Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {m n : ℕ} {a : α → ℝ} {b H : α × α → ℝ} {r : (Fin m → α) → ℝ} {u A : ℝ}

theorem LabelTests.offDiagonal_integral (hx : LabelTests μ r a b)
    (hr : Likelihood (law μ m) r u A) (hm : 0 < m)
    (h : Test H) (hs : ∀ x y, H (x,y) = H (y,x)) :
    (∫ X, r X * offDiagonal (center μ H) X ∂law μ m) =
      m * ((m:ℝ) - 1) * (∫ z, H z * (b z - a z.1 - a z.2 + 1) ∂μ.prod μ) := by
  have hi (i j : Fin m) : Integrable (fun X => r X * center μ H (X i,X j)) (law μ m) :=
    ((center_test h μ).comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).integrable_mul hr.integrable
  let c := ∫ z, H z * (b z - a z.1 - a z.2 + 1) ∂μ.prod μ
  have he (i : Fin m) :
      (∫ X, ∑ j ∈ univ.erase i, r X * center μ H (X i,X j) ∂law μ m) = ((m:ℝ)-1)*c := by
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    refine (sum_congr rfl (g := fun _ => c) (fun j hj =>
      hx.centered hr h hs (mem_erase.mp hj).1.symm)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub hm,Nat.cast_one]
  simp_rw [offDiagonal,mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [he]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]

private theorem ordered_pair_scale {m x y : ℝ} (hm : 2 ≤ m) (hy : 0 ≤ y)
    (h : m * (m-1) * x ≤ y) : m^2 * x ≤ 2 * y := by
  rcases le_total x 0 with hx|hx
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx).trans (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (show m^2 ≤ 2*(m*(m-1)) by nlinarith) hx,h]

theorem Likelihood.correlation (hr : Likelihood (law μ m) r u A)
    (hx : LabelTests μ r a b) (hc : Real.HolderConjugate u (↑(2*n):ℝ))
    (hn : 0 < n) (hm : 2 ≤ m) (K : ℝ) (hK : 1 ≤ K) (H : α × α → ℝ)
    (hH : Measurable H) (hs : ∀ x y, H (x,y) = H (y,x)) (hb : ∀ z, |H z| ≤ 1)
    (hv : ∀ x, (∫ y, H (x,y)^2 ∂μ) ≤ K/m) :
    (m:ℝ)^2 * (∫ z, H z * (b z - a z.1 - a z.2 + 1) ∂μ.prod μ) ≤
      (2 * pairScale n) * A * (√(Pair.testSize μ m H) + √K * Pair.testSize μ m H ^ (↑(2*n):ℝ)⁻¹) := by
  have h : Test H := ⟨hH,1,hb⟩
  have hA := zero_lt_one.trans_le hr.one
  have hm' := zero_lt_two.trans_le hm
  have hl := moment_test hr.nonneg hr.integrable hr.one hc hr.plain_int hr.plain
    (offDiagonal_test (center_test h μ))
  rw [hx.offDiagonal_integral hr hm' h hs] at hl
  have hd := centered_moment hm' hn h hs hb hK (ae_of_all μ hv)
  have h' := hl.trans (mul_le_mul_of_nonneg_left hd hA.le)
  have hp := pairScale_pos n
  have hu : 0 ≤ ∫ z, H z ^ 2 ∂μ.prod μ := integral_nonneg (fun _ => sq_nonneg _)
  refine (ordered_pair_scale (by exact_mod_cast hm) (by positivity) h').trans_eq ?_
  unfold Pair.testSize
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  ring

end FengWangKac.Sharp
