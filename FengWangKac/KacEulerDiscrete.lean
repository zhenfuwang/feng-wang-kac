import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete estimates for implicit Euler in the dual unit ball

The maps T and G specify a family of test vectors and their generator
values. A contraction step on the dual ball yields Lipschitz control
on tests. A second test approximating G x then gives a first-order
expansion between any two grid points, in either time direction.
-/

noncomputable section
open Set

namespace FengWangKac.KacEuler

variable {D E : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {T G : D →ₗ[ℝ] E}

theorem action_bound {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ ≤ 1) (v : E) : |ℓ v| ≤ ‖v‖ :=
  (ℓ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)

theorem action_sub (ℓ φ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) (v w : E) :
    |ℓ v - φ v| ≤ 2 * ‖v - w‖ + |ℓ w - φ w| := by
  have h₁ := abs_le.mp (action_bound hℓ (v - w))
  have h₂ := abs_le.mp (action_bound hφ (v - w))
  rw [map_sub] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,le_abs_self (ℓ w - φ w),neg_abs_le (ℓ w - φ w)]

/-- An Euler chain with a common positive time step. -/
structure Chain (T G : D →ₗ[ℝ] E) (ℓ : E →L[ℝ] ℝ) (h : ℝ) where
  value : ℕ → E →L[ℝ] ℝ
  bounded : ∀ n, ‖value n‖ ≤ 1
  initial : value 0 = ℓ
  step : ∀ n x, value (n + 1) (T x) - value n (T x) = h * value (n + 1) (G x)
  positive : 0 < h

theorem chain_exists {h : ℝ} (hh : 0 < h)
    (step : ∀ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 →
      ∃ φ : E →L[ℝ] ℝ, ‖φ‖ ≤ 1 ∧ ∀ x, φ (T x - h • G x) = ℓ (T x))
    {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ ≤ 1) : Nonempty (Chain T G ℓ h) := by
  let B := {φ : E →L[ℝ] ℝ // ‖φ‖ ≤ 1}
  have hs (φ : B) : ∃ ψ : B, ∀ x, ψ.val (T x - h • G x) = φ.val (T x) := by
    obtain ⟨ψ,hψ,he⟩ := step φ.val φ.property
    exact ⟨⟨ψ,hψ⟩,he⟩
  choose advance hstep using hs
  let v : ℕ → B := fun n => advance^[n] ⟨ℓ,hℓ⟩
  refine ⟨⟨fun n => (v n).val,fun n => (v n).property,rfl,?_,hh⟩⟩
  intro n x
  have he := hstep (v n) x
  rw [map_sub,map_smul,smul_eq_mul] at he
  have hv : v (n+1) = advance (v n) := Function.iterate_succ_apply' _ _ _
  change (v (n+1)).val (T x) - (v n).val (T x) = h * (v (n+1)).val (G x)
  rw [hv]
  linarith only [he]

private theorem forward (a : ℕ → ℝ) (m n : ℕ) (hm : m ≤ n) (C : ℝ)
    (ha : ∀ k, m ≤ k → k < n → |a (k+1) - a k| ≤ C) :
    |a n - a m| ≤ ((n : ℝ) - m) * C := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have ht := ih fun k hk hk' => ha k hk (Nat.lt_succ_of_lt hk')
    have he := ha n hmn (Nat.lt_succ_self n)
    push_cast
    linarith only [ht,he,abs_sub_le (a (n+1)) (a n) (a m)]

private theorem telescope (a : ℕ → ℝ) (m n : ℕ) (C : ℝ)
    (ha : ∀ k : ℕ, |(↑(k+1 : ℕ) : ℝ) - m| ≤ |(n : ℝ) - m| → |a (k+1) - a k| ≤ C) :
    |a n - a m| ≤ |(n : ℝ) - m| * C := by
  rcases le_total m n with hm | hm
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm : (m : ℝ) ≤ n))]
    refine forward a m n hm C fun k hk hk' => ha k ?_
    have he : (m : ℝ) ≤ ↑(k+1 : ℕ) := Nat.cast_le.mpr (Nat.le_succ_of_le hk)
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (sub_le_sub_right (Nat.cast_le.mpr hk') _).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm (n : ℝ),abs_of_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr hm : (n : ℝ) ≤ m))]
    refine forward a n m hm C fun k hk hk' => ha k ?_
    have he : (↑(k+1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hk'
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he),abs_sub_comm (n : ℝ)]
    exact (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ_of_le hk)) _).trans (le_abs_self _)

namespace Chain

variable {h : ℝ} {ℓ : E →L[ℝ] ℝ} (u : Chain T G ℓ h)

theorem lipschitz (x : D) (m n : ℕ) :
    |u.value n (T x) - u.value m (T x)| ≤ |(n : ℝ) - m| * h * ‖G x‖ := by
  rw [mul_assoc]
  refine telescope (fun k => u.value k (T x)) m n _ fun k _ => ?_
  rw [u.step,abs_mul,abs_of_pos u.positive]
  exact mul_le_mul_of_nonneg_left (action_bound (u.bounded _) _) u.positive.le

theorem taylor (x y : D) (m n : ℕ) :
    |u.value n (T x) - u.value m (T x) - ((n : ℝ) * h - m * h) * u.value m (G x)| ≤
      |(n : ℝ) * h - m * h| * (2 * ‖G x - T y‖ + |(n : ℝ) * h - m * h| * ‖G y‖) := by
  let a (k : ℕ) := u.value k (T x) - (k : ℝ) * h * u.value m (G x)
  have he : u.value n (T x) - u.value m (T x) - ((n : ℝ) * h - m * h) * u.value m (G x) =
      a n - a m := by unfold a; ring
  rw [he,← sub_mul,abs_mul,abs_of_pos u.positive,mul_assoc]
  refine telescope a m n _ fun k hk => ?_
  have hd : a (k+1) - a k = h * (u.value (k+1) (G x) - u.value m (G x)) := by
    unfold a
    push_cast
    linarith only [u.step k x]
  rw [hd,abs_mul,abs_of_pos u.positive]
  apply mul_le_mul_of_nonneg_left _ u.positive.le
  refine (action_sub _ _ (u.bounded _) (u.bounded _) (G x) (T y)).trans (add_le_add le_rfl ?_)
  exact (u.lipschitz y m (k+1)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk u.positive.le) (norm_nonneg _))

end Chain
end FengWangKac.KacEuler
