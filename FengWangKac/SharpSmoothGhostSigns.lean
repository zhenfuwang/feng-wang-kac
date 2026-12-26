import FengWangKac.SharpRosenthalTaylor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset

/-!
# Cancellation on the finite cube of signs

Each sign can be reversed without changing the average. This eliminates
the linear term in the Taylor bound for a power of the squared norm.
-/

noncomputable section
open Real Finset
open scoped InnerProductSpace symmDiff
namespace FengWangKac.Sharp.Ghost

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

abbrev Mask (n : ℕ) := Finset (Fin n)

def flip (i : Fin n) : Equiv.Perm (Mask n) where
  toFun s := s ∆ {i}
  invFun s := s ∆ {i}
  left_inv _ := symmDiff_symmDiff_cancel_right _ _
  right_inv _ := symmDiff_symmDiff_cancel_right _ _

def term (u : Fin n → E) (i : Fin n) (s : Mask n) := if i ∈ s then -u i else u i

def partialSum (u : Fin n → E) (I : Finset (Fin n)) (s : Mask n) :=
  ∑ i ∈ I, term u i s

theorem term_flip (u : Fin n → E) (i : Fin n) (s : Mask n) :
    term u i (flip i s) = - term u i s := by
  by_cases h : i ∈ s <;> simp [term,flip,mem_symmDiff,h]

theorem norm_term (u : Fin n → E) (i : Fin n) (s : Mask n) :
    ‖term u i s‖ = ‖u i‖ := by
  simp only [term]
  split <;> simp

theorem partial_flip (u : Fin n → E) {i : Fin n} {I : Finset (Fin n)}
    (hi : i ∉ I) (s : Mask n) : partialSum u I (flip i s) = partialSum u I s := by
  apply sum_congr rfl
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp [term,flip,mem_symmDiff,h]

variable [InnerProductSpace ℝ E]

theorem cancel (u : Fin n → E) {i : Fin n} {I : Finset (Fin n)} (hi : i ∉ I) (r : ℕ) :
    (∑ s, (‖partialSum u I s‖^2)^r * ⟪partialSum u I s,term u i s⟫_ℝ) = 0 := by
  let f (s : Mask n) := (‖partialSum u I s‖^2)^r * ⟪partialSum u I s,term u i s⟫_ℝ
  have h := Equiv.sum_comp (flip i) f
  have he (s : Mask n) : f (flip i s) = - f s := by
    simp [f,partial_flip u hi,term_flip]
  simp_rw [he,sum_neg_distrib] at h
  change (∑ s, f s) = 0
  linarith only [h]

theorem norm_step (w v : E) (r : ℕ) :
    (‖v+w‖^2)^(r+1) ≤ (‖w‖^2)^(r+1) + 2*(r+1:ℝ)*(‖w‖^2)^r * ⟪w,v⟫_ℝ +
      Rosenthal.jump (r+1) * ((‖w‖^2)^r * ‖v‖^2 + (‖v‖^2)^(r+1)) := by
  have h : ⟪w,v⟫_ℝ^2 ≤ ‖w‖^2 * ‖v‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  have ht := Rosenthal.taylor (Nat.succ_pos r) (sq_nonneg ‖w‖) (sq_nonneg ‖v‖) h
  rw [Nat.succ_sub_one,Nat.cast_succ] at ht
  rw [add_comm v w,norm_add_sq_real]
  exact ht

end FengWangKac.Sharp.Ghost
