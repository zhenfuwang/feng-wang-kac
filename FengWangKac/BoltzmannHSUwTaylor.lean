import FengWangKac.SharpRosenthal

/-! # A moment recursion with quadratic leading coefficient -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped ENNReal Topology
namespace FengWangKac.Boltzmann.Continuation.Fluctuation
open Sharp Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r n : ℕ} {f g : α → ℝ}
  {w v z a b c d s t B C D K R M : ℝ}
/-- At a fixed exponent, only the coefficient of the term linear in
the variance affects the asymptotic growth of normalized moments. -/
theorem near (hr : 0 < r) :
    ∃ R > (0:ℝ), ∀ ⦃w v z : ℝ⦄, 0 ≤ w → 0 ≤ v → z^2 ≤ w*v → R*v ≤ w →
    (w+2*z+v)^r ≤ w^r + 2 * r * w^(r-1)*z + 4 * (r:ℝ)^2 * (w^(r-1)*v) := by
  induction r,hr using Nat.le_induction with
  | base =>
    refine ⟨1,one_pos,fun _ _ _ _ hv _ _ => ?_⟩
    norm_num
    linarith
  | succ r hr ih =>
    obtain ⟨R,hR,h⟩ := ih
    let d := 4 * (r:ℝ)^2
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hd : 1 ≤ d := by unfold d; nlinarith
    have hd' := zero_lt_one.trans_le hd
    refine ⟨R + d^2,by positivity,?_⟩
    intro w v z hw hv hz hR'
    have h₁ := h hw hv hz (by nlinarith [mul_nonneg (sq_nonneg d) hv])
    have h₂ : d * v ≤ w := by
      nlinarith [mul_le_mul_of_nonneg_right (show d ≤ d^2 by nlinarith) hv,
        mul_nonneg hR.le hv]
    have h₃ : d * |z| ≤ w := by
      apply le_of_sq_le_sq _ hw
      rw [mul_pow,sq_abs]
      have hk : d^2*v ≤ w := by nlinarith [mul_nonneg hR.le hv]
      exact (mul_le_mul_of_nonneg_left hz (sq_nonneg d)).trans
        (by rw [mul_left_comm]; nlinarith [mul_le_mul_of_nonneg_left hk hw])
    have ha : |2*z| ≤ w+v := le_of_sq_le_sq
      (by rw [sq_abs]; nlinarith [sq_nonneg (w-v)]) (add_nonneg hw hv)
    have hn : 0 ≤ w + 2*z + v := by linarith [(abs_le.mp ha).1]
    have hz' : z ≤ w := by
      linarith only [h₃,le_abs_self z,le_mul_of_one_le_left (abs_nonneg z) hd]
    have h₄ : d * (2*z+v) ≤ 3*w := by
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (le_abs_self z) hd'.le]
    have h₅ : 2 * r * z * (2*z+v) + d * v * (2*z+v) ≤ (6*r+3)*w*v := by
      linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg r : 0 ≤ (r:ℝ)),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz' hv) (Nat.cast_nonneg r : 0 ≤ (r:ℝ)),
        mul_le_mul_of_nonneg_right h₄ hv]
    rw [pow_succ,Nat.cast_succ,Nat.succ_sub_one,pow_succ]
    refine (mul_le_mul_of_nonneg_right h₁ hn).trans ?_
    have hw' : w ^ r = w^(r-1)*w := by rw [← pow_succ,Nat.sub_add_cancel hr]
    simp only [hw'] at *
    unfold d at h₅
    linarith only [mul_le_mul_of_nonneg_left h₅ (pow_nonneg hw (r-1)),
      mul_nonneg (Nat.cast_nonneg r : 0 ≤ (r:ℝ)) (mul_nonneg (pow_nonneg hw (r-1))
        (mul_nonneg hw hv))]

theorem taylor_exists (hr : 0 < r) :
    ∃ C > (0:ℝ), ∀ ⦃w v z : ℝ⦄, 0 ≤ w → 0 ≤ v → z^2 ≤ w*v →
    (w+2*z+v)^r ≤ w^r + 2*r*w^(r-1)*z + 4*(r:ℝ)^2*(w^(r-1)*v) + C*v^r := by
  obtain ⟨R,hR,h⟩ := near hr
  have hj := jump_pos r
  refine ⟨jump r * (R^(r-1)+1),by positivity,?_⟩
  intro w v z hw hv hz
  rcases le_total (R*v) w with h'|h'
  · exact le_add_of_le_of_nonneg (h hw hv hz h') (by positivity)
  have he : w^(r-1)*v ≤ R^(r-1)*v^r := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw h' _) hv).trans_eq ?_
    rw [mul_pow,mul_assoc,← pow_succ,Nat.sub_add_cancel hr]
  refine (Rosenthal.taylor hr hw hv hz).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he hj.le,
    show 0 ≤ 4*(r:ℝ)^2*(w^(r-1)*v) by positivity]

def defect (r : ℕ) := if hr : 0 < r then (taylor_exists hr).choose else 1

theorem defect_pos (r : ℕ) : 0 < defect r := by
  rw [defect]
  split
  · next hr => exact (taylor_exists hr).choose_spec.1
  exact one_pos

theorem local_taylor (hr : 0 < r) (hw : 0 ≤ w) (hv : 0 ≤ v) (hz : z^2 ≤ w*v) :
    (w+2*z+v)^r ≤ w^r + 2*r*w^(r-1)*z + 4*(r:ℝ)^2*(w^(r-1)*v) + defect r*v^r := by
  rw [defect,dif_pos hr]
  exact (taylor_exists hr).choose_spec.2 hw hv hz

end FengWangKac.Boltzmann.Continuation.Fluctuation
