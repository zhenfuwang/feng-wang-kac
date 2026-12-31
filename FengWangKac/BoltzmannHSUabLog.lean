import FengWangKac.BoltzmannHSUaaLoss

/-! # A logarithmic difference bound adapted to an angular scale -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z q a₁ a₂ a₃ a₄ P E U₀ : ℝ}

def power (m : ℕ) : ℝ := 1 - 1 / ((m:ℝ)+1)

theorem power_one (m : ℕ) : power m < 1 := by unfold power; simpa using
  (by positivity : 0 < 1 / ((m:ℝ)+1))

theorem power_pos (hm : 0 < m) : 0 < power m := by
  rw [power,sub_pos,div_lt_iff₀ (by positivity)]
  simpa using (Nat.cast_pos (α := ℝ)).mpr hm

theorem power_factor (m : ℕ) (hq : 0 < q) :
    ∃ x : ℝ, 0 < x ∧ x ^ m = q ^ power m ∧ x ^ m * x = q := by
  let d := 1 / ((m:ℝ)+1)
  have h₁ : d * m = power m := by unfold d power; field_simp; ring
  have h₂ : d * (m+1 : ℕ) = (1:ℝ) := by unfold d; push_cast; field_simp
  refine ⟨q^d,by positivity,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hq.le,h₁]
  rw [← pow_succ,← Real.rpow_mul_natCast hq.le,h₂,Real.rpow_one]

theorem log_forward (hm : 0 < m) (hx : 0 < a₁) (hy : 0 < y) (hz : 0 < z) :
    y * (log z - log y) ≤ |z-y| / a₁ + a₁^m * y := by
  rw [← Real.log_div hz.ne' hy.ne']
  by_cases hs : a₁ ≤ 1
  · have ht : y * log (z/y) ≤ z-y := by
      refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hy.le).trans_eq ?_
      field_simp
    refine ht.trans ((le_abs_self _).trans ?_)
    exact (le_div_iff₀ hx |>.mpr (mul_le_of_le_one_right (abs_nonneg _) hs)).trans
      (le_add_of_nonneg_right (by positivity))
  have hl : 1 ≤ a₁ := le_of_not_ge hs
  have hlog : log (z/y) ≤ z/y/a₁ - 1 + a₁^m := by
    have hh := log_le_sub_one_of_pos (by positivity : 0 < z/y/a₁)
    rw [Real.log_div (by positivity) hx.ne'] at hh
    linarith only [hh,(Real.log_le_self hx.le).trans (le_self_pow₀ hl hm.ne')]
  refine (mul_le_mul_of_nonneg_left hlog hy.le).trans ?_
  have he : y * (z/y/a₁ - 1 + a₁^m) = z/a₁ - y + a₁^m*y := by field_simp
  rw [he]
  have hh : z/a₁ - y ≤ |z-y|/a₁ := by
    rw [sub_le_iff_le_add,div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
    linarith only [le_abs_self (z-y),le_mul_of_one_le_right hy.le hl]
  exact add_le_add hh le_rfl

theorem log_tail (hx : 0 < a₁) (hy : 0 < y) (m : ℕ) :
    log y ≤ a₁^m * y + m * a₁⁻¹ := by
  have he := Real.log_le_self (by positivity : 0 ≤ a₁^m * y)
  rw [Real.log_mul (by positivity) hy.ne',Real.log_pow] at he
  have hh := Real.log_le_self (by positivity : 0 ≤ a₁⁻¹)
  rw [Real.log_inv] at hh
  linarith only [he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

theorem polynomial_tail (hx : 0 < a₁) (hp : 1 ≤ P) (m : ℕ) :
    P ≤ a₁^m * P^(m+1) + a₁⁻¹ := by
  by_cases h : a₁ * P ≤ 1
  · have hh : P ≤ a₁⁻¹ := by rw [← one_div,le_div_iff₀ hx,mul_comm]; exact h
    have : 0 ≤ P := by linarith
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  have h₁ : 1 ≤ a₁ * P := le_of_not_ge h
  have h₂ := one_le_pow₀ (n := m) h₁
  rw [mul_pow] at h₂
  rw [pow_succ,← mul_assoc]
  exact (le_mul_of_one_le_left (by linarith : 0 ≤ P) h₂).trans
    (le_add_of_nonneg_right (by positivity))

theorem log_absolute (hm : 0 < m) (hx : 0 < a₁) (hy : 0 < y) (hz : 0 < z)
    (hp : 1 ≤ P) (hC : 1 ≤ C) (hl : -log z ≤ C * P) :
    y * |log z - log y| ≤
      2*(C+m+1) * (|z-y|/a₁ + a₁^m * (P^(m+1) * y + y^2)) := by
  have h₁ := one_le_pow₀ (n := m+1) hp
  have h₂ : 0 ≤ C := by linarith
  have h₃ : 0 ≤ P := by linarith
  have h₄ : 0 ≤ (m:ℝ) := by positivity
  let T := |z-y|/a₁ + a₁^m * (P^(m+1) * y + y^2)
  have h₆ : 0 ≤ T := by unfold T; positivity
  have h₇ : |z-y|/a₁ + a₁^m * y ≤ T := by
    unfold T
    gcongr
    exact (le_mul_of_one_le_left hy.le h₁).trans (le_add_of_nonneg_right (by positivity))
  have h₈ : 2*T ≤ 2*(C+m+1)*T := by gcongr; linarith
  rcases le_total (log y) (log z) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (log_forward hm hx hy hz).trans (h₇.trans
      ((le_mul_of_one_le_left h₆ (by norm_num : (1:ℝ) ≤ 2)).trans h₈))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases hsmall : y ≤ 2*z
  · have hzy : z ≤ y := (Real.log_le_log_iff hz hy).mp h
    have hh := log_forward hm hx hz hy
    rw [abs_sub_comm] at hh
    calc
      y * (log y - log z) ≤ 2*z * (log y - log z) := by gcongr; linarith
      _ ≤ 2 * (|z-y|/a₁ + a₁^m*y) := by rw [mul_assoc]; gcongr; exact hh.trans (by gcongr)
      _ ≤ 2*T := by gcongr
      _ ≤ _ := h₈
  have hbound : y * a₁⁻¹ ≤ 2 * (|z-y|/a₁) := by
    rw [← div_eq_mul_inv,← mul_div_assoc]
    gcongr
    linarith only [neg_le_abs (z-y),not_le.mp hsmall]
  have hf := mul_le_mul_of_nonneg_left (polynomial_tail hx hp m) h₂
  have hu := log_tail hx hy m
  refine (mul_le_mul_of_nonneg_left
    (show log y - log z ≤ a₁^m*y+C*(a₁^m*P^(m+1))+(C+m)*a₁⁻¹ by
      linarith only [hl,hf,hu]) hy.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hbound (add_nonneg h₂ h₄),
    show 0 ≤ |z-y|/a₁ by positivity,
    show 0 ≤ (2*C+2*m+1)*a₁^m*y^2 by positivity,
    show 0 ≤ (C+2*m+2)*a₁^m*P^(m+1)*y by positivity]

theorem log_power (hm : 0 < m) (hq : 0 < q) (hy : 0 < y) (hz : 0 < z)
    (hp : 1 ≤ P) (hC : 1 ≤ C) (hl : -log z ≤ C * P) :
    y * |log z - log y| ≤
      2*(C+m+1) * q^power m * (|z-y|/q + P^(m+1)*y + y^2) := by
  obtain ⟨x,hx,hα,hq'⟩ := power_factor m hq
  refine (log_absolute hm hx hy hz hp hC hl).trans_eq ?_
  rw [← hα,← hq']
  field_simp
  ring

theorem mixed_log (hm : 0 < m) (hq : 0 < q) (hy : 0 < y) (hz : 0 < z)
    (hp : 1 ≤ P) (hC : 1 ≤ C) (hl : -log z ≤ C * P) (hd : 0 ≤ d) :
    (2*y) * |log z - log y| * d ≤
      4*(C+m+1) * q^power m *
        (|z-y| *d/q + (d^2 + (P^(2*(m+1))*y^2 + (y^2)^2))) := by
  rw [mul_assoc 2,mul_assoc 2]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (log_power hm hq hy hz hp hC hl) hd) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_assoc (2 * (C + m + 1) * q ^ power m),← mul_assoc 2 (_ * _ * _),
      ← mul_assoc 2,← mul_assoc 2,show (2:ℝ) * 2 = 4 by norm_num]
  have hCp : 0 ≤ C := by linarith
  gcongr
  rw [mul_comm 2 (m+1),pow_mul]
  rw [add_mul,add_mul,div_mul_eq_mul_div]
  linarith only [sq_nonneg (P^(m+1)*y-d),sq_nonneg (y^2-d),sq_nonneg (P^(m+1)*y),
    sq_nonneg (y^2)]

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
