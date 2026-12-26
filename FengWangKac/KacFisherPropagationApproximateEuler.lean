import FengWangKac.KacEuler

/-!
# Approximate Euler steps in the dual unit ball

A residual bounded by hε per step suffices for Lipschitz and Taylor
estimates on any fixed time interval. The second observable in the
Taylor estimate approximates the generator value in the primal norm.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace FengWangKac.KacFisherPropagation.Time
open KacEuler

variable {D E : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {T G : D →ₗ[ℝ] E}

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
    (ha : ∀ k : ℕ, (k ≤ n ∨ k ≤ m) → |(k : ℝ) - m| ≤ |(n : ℝ) - m| →
      |a (k+1) - a k| ≤ C) :
    |a n - a m| ≤ |(n : ℝ) - m| * C := by
  rcases le_total m n with hm | hm
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm : (m : ℝ) ≤ n))]
    refine forward a m n hm C fun k hk hk' => ha k (.inl hk'.le) ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk : (m:ℝ) ≤ k))]
    exact (sub_le_sub_right (Nat.cast_le.mpr hk'.le) _).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_sub_comm (n : ℝ),abs_of_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr hm : (n : ℝ) ≤ m))]
    refine forward a n m hm C fun k hk hk' => ha k (.inr hk'.le) ?_
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk'.le : (k:ℝ) ≤ m)),
      abs_sub_comm (n : ℝ)]
    exact (sub_le_sub_left (Nat.cast_le.mpr hk) _).trans (le_abs_self _)

def Step (T G : D →ₗ[ℝ] E) (u : ℕ → E →L[ℝ] ℝ) (h M ε : ℝ) (x : D) :=
  ∀ k : ℕ, (k:ℝ) * h ≤ M → |u (k+1) (T x) - u k (T x) - h * u k (G x)| ≤ h * ε

variable {u : ℕ → E →L[ℝ] ℝ} {h M ε : ℝ} {m n : ℕ}

private theorem inside (hh : 0 < h) (hm : (m:ℝ)*h ≤ M) (hn : (n:ℝ)*h ≤ M)
    {k : ℕ} (hk : k ≤ n ∨ k ≤ m) : (k:ℝ)*h ≤ M := by
  rcases hk with hk | hk
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans hn
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le).trans hm

theorem lipschitz (hu : ∀ k, ‖u k‖ ≤ 1) (hh : 0 < h) (hm : (m:ℝ)*h ≤ M)
    (hn : (n:ℝ)*h ≤ M) {x : D} (hx : Step T G u h M ε x) :
    |u n (T x) - u m (T x)| ≤ |(n:ℝ)*h - m*h| * (‖G x‖ + ε) := by
  rw [← sub_mul,abs_mul,abs_of_pos hh,mul_assoc]
  refine telescope (fun k => u k (T x)) m n _ fun k hk _ => ?_
  rw [mul_add,add_comm (h * ‖G x‖)]
  refine (abs_sub_le _ (u k (T x) + h * u k (G x)) _).trans (add_le_add ?_ ?_)
  · rw [← sub_sub]
    exact hx k (inside hh hm hn hk)
  · rw [add_sub_cancel_left,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (action_bound (hu _) _) hh.le

theorem taylor (hu : ∀ k, ‖u k‖ ≤ 1) (hh : 0 < h) (hm : (m:ℝ)*h ≤ M)
    (hn : (n:ℝ)*h ≤ M) {x y : D} (hx : Step T G u h M ε x)
    (hy : Step T G u h M ε y) (hε : 0 ≤ ε) :
    |u n (T x) - u m (T x) - ((n:ℝ)*h - m*h) * u m (G x)| ≤
      |(n:ℝ)*h - m*h| * (ε + (2 * ‖G x - T y‖ + |(n:ℝ)*h - m*h| * (‖G y‖ + ε))) := by
  let a (k : ℕ) := u k (T x) - (k:ℝ) * h * u m (G x)
  have he : u n (T x) - u m (T x) - ((n:ℝ)*h - m*h) * u m (G x) = a n - a m :=
    by unfold a; ring
  rw [he,← sub_mul,abs_mul,abs_of_pos hh,mul_assoc]
  refine telescope a m n _ fun k hk hd => ?_
  have hi := inside hh hm hn hk
  have ha : a (k+1) - a k = (u (k+1) (T x) - u k (T x) - h * u k (G x)) +
      h * (u k (G x) - u m (G x)) := by unfold a; push_cast; ring
  rw [ha,mul_add h ε]
  refine (abs_add_le _ _).trans (add_le_add (hx _ hi) ?_)
  rw [abs_mul,abs_of_pos hh]
  refine mul_le_mul_of_nonneg_left ((action_sub _ _ (hu k) (hu m) (G x) (T y)).trans
    (add_le_add le_rfl ?_)) hh.le
  refine (lipschitz hu hh hm hi hy).trans ?_
  rw [← sub_mul,abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hh.le)
    (add_nonneg (norm_nonneg _) hε)

end FengWangKac.KacFisherPropagation.Time
