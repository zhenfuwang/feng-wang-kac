import FengWangKac.BoltzmannHSUeLeibniz

/-! # Angular cancellation for translations of arbitrary order -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

theorem mirror_branch (γ s : ℝ) (X : Spin) (xs : List Velocity) (f : Velocity → ℝ) :
    branch xs (Third.mirror γ s X f) = Third.mirror γ s X (branch xs f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [branch,ih,mirror_inc,branch]

theorem Holder.second (hf : Holder k α M (d+2) f)
    (ha : α ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hw : Fits xs h) (hn : xs.length ≤ d+2+2)
    (v : Velocity) :
    |inc x (branch xs f) v + inc (-x) (branch xs f) v| ≤
      budget k (d+2) M * h^(rate d α xs.length) * ‖x‖^2 := by
  by_cases hz : x = 0
  · simp [hz,inc]
  have hp := norm_pos_iff.mpr hz
  obtain ⟨ξ,hξ,hx'⟩ := unit_step hp (le_refl ‖x‖)
  obtain ⟨η,hη,hy'⟩ := unit_step hp (le_of_eq (norm_neg x))
  have he : inc x (branch xs f) v + inc (-x) (branch xs f) v =
      -branch (x :: -x :: xs) f v := by
    simp only [branch,inc,add_neg_cancel_right]
    ring
  rw [he,abs_neg,hy']
  conv_lhs => arg 1; arg 1; arg 1; rw [hx']
  obtain ⟨r,_,hi⟩ := branch_mean hf.c1 hp ξ ((‖x‖ • η) :: xs) v
  obtain ⟨t,_,hj⟩ := branch_mean (hf.next hξ).c1 hp η xs (v+r • ξ)
  rw [hi,hj,abs_mul,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (((hf.next hξ).next hη).uniform ha hh hw hn _) hp.le) hp.le).trans_eq (by ring)

theorem rate_mono (d : ℕ) (α : ℝ) (n : ℕ) :
    rate d α n ≤ rate (d+2) α n :=
  min_le_min le_rfl (add_le_add (Nat.cast_le.mpr (by omega)) le_rfl)

theorem Holder.mirror (hf : Holder k α M (d+2) f)
    (ha : α ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hw : Fits xs h) (hn : xs.length ≤ d+2+2)
    (hγ : VerySoft γ) (hs : FoldAngle s) (X : Spin) (v : Velocity) :
    |branch xs (Third.mirror γ s X f) v| ≤
      (36*budget k (d+2) M * spinWeight X) * (s^2*h^(rate d α xs.length)) := by
  let K := budget k (d+2) M * h^(rate d α xs.length)
  let g := branch xs f
  have hM := budget_nonneg k (d+2) hf.nonneg
  have h₀ := hh.1
  have hK : 0 ≤ K := by unfold K; positivity
  have hu (w) : |g w| ≤ K := (hf.uniform ha hh hw hn w).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2
      (rate_mono d α xs.length)) hM)
  have hw' (y) : |inc y g v + inc (-y) g v| ≤ 4*K*‖y‖^2 := by
    exact (hf.second ha hh hw hn (x := y) v).trans
      (mul_le_mul_of_nonneg_right (show K ≤ 4*K by linarith) (sq_nonneg _))
  have hi := zero_le_one.trans (hs.gain_ge hγ)
  have hx := spinWeight_one X
  have hX := zero_le_one.trans hx
  have ht := pow_le_pow_left₀ hs.sin_nonneg (sin_le hs.1.le) 2
  have hj := (recoil_sq hs X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)) hX)
  have hy := (hw' (recoil s X)).trans (mul_le_mul_of_nonneg_left hj (by positivity))
  have hd := (hs.gain_defect hγ).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  have he : Third.mirror γ s X g v =
      gainFactor γ s * (inc (recoil s X) g v + inc (-recoil s X) g v) +
      (gainFactor γ s - 1)*(2*g v) := by unfold Third.mirror inc; ring
  rw [mirror_branch]
  change |Third.mirror γ s X g v| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hi,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
  refine (add_le_add (mul_le_mul (hs.gain_le hγ) hy (abs_nonneg _) zero_le_two)
    (mul_le_mul hd (mul_le_mul_of_nonneg_left (hu _) zero_le_two)
      (by positivity) (by positivity))).trans ?_
  have hv := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ K*s^2)
  unfold K at *
  linarith only [hv]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
