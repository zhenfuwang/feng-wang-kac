import FengWangKac.SharpBalanceColumn

/-! # Polynomial tests of the density difference and the transport column -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}


variable {c Q C : ℝ}

def varCost (c Q : ℝ) (m : ℕ) := √6 * √(Cross.tailCost c Q (2*m))

theorem variation_growth (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hs : Measurable (g+f)) (hc : 0 < c) (hq : Common.Tail (g+f) c Q)
    {b : Velocity → ℝ} (hm : Measurable b) {m : ℕ} (hn : 0 < m)
    (hp : 0 ≤ C) (hb : ∀ v, ‖b v‖ ≤ C * bracket v^m) :
    Integrable (fun v => b v * (g v - f v)) ∧
    |∫ v, b v * (g v - f v)| ≤ varCost c Q m * C * √(First.entropy g f) := by
  have hu (v) : 0 ≤ (g+f) v := add_nonneg (t.pos v) (h.profile.pos v).le
  obtain ⟨hi,ha⟩ := Cross.tail_moment hq hc hs hu (show 0 < 2*m by omega)
  have he (v) : ‖b v^2 * (g v+f v)‖ ≤ C^2 * (bracket v^(2*m) * (g+f) v) := by
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ g v+f v from hu v),norm_pow,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hu v)
    rw [mul_comm 2 m,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb v) _
  have hi' := (hi.const_mul (C^2)).mono' (((hm.pow_const 2).mul hs).aestronglyMeasurable)
    (ae_of_all _ he)
  have hk : (∫ v, b v^2 * (g v + f v)) ≤ C^2 * Cross.tailCost c Q (2*m) := by
    refine (integral_mono hi' (hi.const_mul (C^2))
      (fun v => (Real.le_norm_self _).trans (he v))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  obtain ⟨hj,hj'⟩ := variation h t hm hi' hk
  refine ⟨hj,hj'.trans_eq ?_⟩
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 6),sqrt_mul (sq_nonneg _),sqrt_sq hp]
  unfold varCost
  ring

def transportCost (l L G H c Q : ℝ) := varCost c Q 2 * colCost l L G H

theorem column_action (h : Frame l L G H p M r f P R A) (t : Observable P f g φ D)
    (hs : Measurable (g+f)) (hc : 0 < c) (hq : Common.Tail (g+f) c Q) :
    let μ := (h.profile.toPositiveDensity.law : Measure Velocity)
    Integrable (fun w => column μ f φ w * g w) ∧
    |∫ w, column μ f φ w * g w| ≤ transportCost l L G H c Q * √(First.entropy g f) * √D := by
  intro μ
  obtain ⟨hm,hi,he⟩ := column_zero h t
  obtain ⟨hj,hb⟩ := variation_growth h t hs hc hq hm (by decide : 0 < 2)
    (mul_nonneg (colCost_nonneg h) (sqrt_nonneg D)) (column_le h t)
  have hk : Integrable (fun w => column μ f φ w * g w) := by
    simpa only [mul_sub,sub_add_cancel] using hj.add'' hi
  refine ⟨hk,?_⟩
  simp only [mul_sub] at hb
  rw [integral_sub hk hi,he,sub_zero] at hb
  exact hb.trans_eq (by unfold transportCost; ring)

end FengWangKac.Sharp.Balance
