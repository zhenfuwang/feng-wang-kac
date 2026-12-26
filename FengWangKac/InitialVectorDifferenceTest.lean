import FengWangKac.InitialVectorDifferenceLine
import FengWangKac.InitialVectorDifferencePenalty

/-! # Differential maximum argument for vector increments -/

noncomputable section
open Real Set Finset Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.InitialVectorDifference
open InitialDifference

variable {ι : Type*} [Fintype ι] {g : ι → ℝ → Velocity → ℝ}
  {A B L D t : ℝ} {y x h : Velocity}

private theorem spatial_bound (hg : ∀ i, ContDiff ℝ (1+1) (g i t))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : ‖x-y‖ ≤ 1) (hh : ‖h‖ ≤ 1)
    (hm : ∀ p q : Velocity, IsLocalMax
      (fun r : ℝ => energy g t (x+r • p) (h+r • q) -
        quartic A B y (x+r • p) (h+r • q)) 0) (S b : DiffusionFrame) :
    (∑ i, (2 * diff (g i t) x h * coupled (g i t) S b x h +
      2 * ∑ k, speed (g i t) x h (S k) (b k) ^ 2)) ≤
      10 * B * ‖h‖^4 * frameTrace S + (12*A+50*B) * ‖h‖^2 * frameTrace b := by
  rw [← energy_lap hg]
  simp only [frameTrace,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ := energy_line hg x h (S i) (b i)
  have h₂ := (quartic_line A B y x h (S i) (b i)).1
  have h₃ := h₁.sub h₂
  have h₄ := second_nonpos_at_max (h₃.differentiable (by simp))
    (h₃.deriv'.differentiable le_rfl 0) (hm (S i) (b i))
  rw [second_sub h₁ h₂] at h₄
  exact (sub_nonpos.mp h₄).trans (quartic_le hA hB hx hh (S i) (b i))

theorem no_max (hg : ∀ i, ContDiff ℝ (1+1) (g i t))
    (hd : ∀ i, DifferentiableAt ℝ (fun s => diff (g i s) x h) t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 < L) (ht : 0 < t)
    (hLt : L*t ≤ 1) (hx : ‖x-y‖ ≤ 1) (hh : ‖h‖ ≤ 1) (hn : h ≠ 0)
    (hc : ComparisonData g D t x h)
    (hbig : D + 10*B*D + (12*(A+1)+50*B)*D < L)
    (hm : ∀ s ∈ Icc 0 t, test g A B L y s x h ≤ test g A B L y t x h)
    (hs : ∀ p q : Velocity,
      IsLocalMax (fun r : ℝ => test g A B L y t (x+r • p) (h+r • q)) 0) : False := by
  obtain ⟨S,b,hS,hb,hr⟩ := hc
  have hp := ((((hasDerivAt_id' t).const_mul L).const_add A).add_const
    (B * (‖x-y‖^2 + ‖h‖^2))).const_mul (‖h‖^4)
  have hd' := (energy_time hd).sub hp
  have h₁ := time_nonneg_at_max ht hd'.differentiableAt hm
  rw [hd'.deriv] at h₁
  have h₂ := spatial_bound (A := A+L*t) hg (by positivity) hB hx hh hs S b
  have h₃ := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 10 * B * ‖h‖^4)
  have h₄ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (12*(A+1)+50*B) * ‖h‖^2)
  have h₅ := mul_le_mul_of_nonneg_right hLt
    (show 0 ≤ ‖h‖^2 * frameTrace b from mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h₆ := mul_lt_mul_of_pos_right hbig (pow_pos (norm_pos_iff.mpr hn) 4)
  simp only [speed,sum_add_distrib] at h₂
  simp only [mul_sub,sum_sub_distrib] at hr
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hr]

end FengWangKac.InitialVectorDifference
