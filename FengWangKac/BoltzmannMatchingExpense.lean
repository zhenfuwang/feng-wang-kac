import FengWangKac.BoltzmannMatchingTaken

/-! # Exponential price of occupying labels and logarithmic price of deleting two labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}

theorem weighted_exp {α : Type*} (S : Finset α) (a b : α → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hS : 1 ≤ ∑ x ∈ S, a x) :
    exp ((∑ x ∈ S, b x * a x) / ∑ x ∈ S, a x) ≤
      ∑ x ∈ S, exp (b x) * a x := by
  let m := (∑ x ∈ S, b x * a x) / ∑ x ∈ S, a x
  have hm : m * (∑ x ∈ S, a x) = ∑ x ∈ S, b x * a x :=
    div_mul_cancel₀ _ (one_pos.trans_le hS).ne'
  have ht (x : α) : exp m * (b x * a x - m * a x + a x) ≤ exp (b x) * a x := by
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_one_le_exp (b x - m)) (exp_pos m).le) (ha x)
    rw [← exp_add,add_sub_cancel] at he
    linarith only [he]
  refine (le_mul_of_one_le_right (exp_pos m).le hS).trans ?_
  refine le_trans (le_of_eq ?_) (sum_le_sum (s := S) fun x _ => ht x)
  rw [← Finset.mul_sum,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,hm,sub_self,zero_add]

theorem occupied_exp (I : Finset (Fin n)) (hw : ∀ e, 0 ≤ w e) :
    exp (∑ i, occupied I w i) ≤ partition I (fun e => exp 2 * w e) := by
  rw [occupied_total]
  refine (weighted_exp (family I) (fun M => ∏ e ∈ M, w e) (fun M => 2*(M.card:ℝ))
    (fun _ => prod_nonneg fun _ _ => hw _) (one_le I hw)).trans_eq ?_
  refine sum_congr rfl fun M _ => ?_
  rw [Finset.prod_mul_distrib,prod_const,mul_comm 2,Real.exp_nat_mul]

theorem deletion_log {x y : ℝ} (hy : 0 < y) (hl : y ≤ x) (hk : 0 ≤ K)
    (hu : x ≤ exp K * y) :
    log (x/y) ≤ 2*(1+K)*(1-y/x) := by
  have hx := hy.trans_le hl
  have h₀ : 0 ≤ 1-y/x := sub_nonneg.mpr ((div_le_one hx).mpr hl)
  rcases le_total x (2*y) with h|h
  · have ht : x / y - 1 ≤ 2*(1-y/x) := by
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
    exact ((log_le_sub_one_of_pos (div_pos hx hy)).trans ht).trans
      (mul_le_mul_of_nonneg_right (by linarith) h₀)
  have ht : 1/2 ≤ 1-y/x := by
    rw [le_sub_comm,div_le_iff₀ hx]
    linarith
  refine ((log_le_iff_le_exp (div_pos hx hy)).mpr ((div_le_iff₀ hy).mpr hu)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*(1+K))]

theorem delete_two (hi : i ∈ I) (hj : j ∈ I.erase i)
    (hw : ∀ e, 0 ≤ w e) (hk : 0 ≤ K)
    (hb : ∀ l : Fin n, 1 + ∑ k, w (link l k) ≤ exp K) :
    log (partition I w / partition ((I.erase i).erase j) w) ≤
      2*(1+2*K)*(occupied I w i + occupied I w j) := by
  have he {J : Finset (Fin n)} {k} (h : k ∈ J) :
      partition J w ≤ exp K * partition (J.erase k) w :=
    (partition_delete_le h hw).trans (mul_le_mul_of_nonneg_right
      ((add_le_add (le_refl _) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => hw _))).trans (hb k)) (zero_le_one.trans (one_le _ hw)))
  have ht := (he hi).trans (mul_le_mul_of_nonneg_left (he hj) (exp_pos K).le)
  rw [← mul_assoc,← exp_add,← two_mul] at ht
  exact (deletion_log (one_pos.trans_le (one_le _ hw))
    (partition_mono hw ((erase_subset _ _).trans (erase_subset _ _))) (by positivity) ht).trans
      (mul_le_mul_of_nonneg_left (occupied_union hw I i j) (by positivity))

end Matching

end FengWangKac.Boltzmann
