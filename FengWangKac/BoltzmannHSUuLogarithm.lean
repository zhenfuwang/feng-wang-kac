import FengWangKac.BoltzmannHSUtStrong

/-! # Logarithmic test bounds under a Gaussian floor -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
theorem trade (hδ : 0 < δ) (A : ℝ) (v : Velocity) :
    A * ‖v‖^2 ≤ δ * quartic v + A^2 / δ := by
  rw [quartic,add_comm (δ * _),← sub_le_iff_le_add,le_div_iff₀ hδ]
  nlinarith [sq_nonneg (δ*‖v‖^2-A),sq_nonneg (δ*‖v‖^2),sq_nonneg A,
    mul_nonneg (sq_nonneg δ) (sq_nonneg ‖v‖)]

def allowance (c A δ : ℝ) := 1 + |log c| + |log δ| + A^2/δ

theorem allowance_pos (hδ : 0 < δ) (c A : ℝ) : 0 < allowance c A δ := by
  unfold allowance
  positivity

theorem slope_estimate (hδ : 0 < δ) (hc : 0 < c) (hx : bell c A v ≤ x) :
    |log x + 1| ≤ allowance c A δ + δ * quartic v + δ * x := by
  have hb : 0 < bell c A v := mul_pos hc (exp_pos _)
  have hx' := hb.trans_le hx
  have hl := log_le_log hb hx
  rw [bell,log_mul hc.ne' (exp_pos _).ne',log_exp] at hl
  have hu := log_le_sub_one_of_pos (mul_pos hδ hx')
  rw [log_mul hδ.ne' hx'.ne'] at hu
  rw [abs_le,allowance]
  have hq := mul_nonneg hδ.le (quartic_nn v)
  constructor
  · linarith only [hl,trade hδ A v,mul_pos hδ hx',neg_le_abs (log c),abs_nonneg (log δ)]
  · linarith only [hδ,hu,hq,abs_nonneg (log c),neg_le_abs (log δ),
      div_nonneg (sq_nonneg A) hδ.le]

def excess (δ : ℝ) (v : Velocity) (x y : ℝ) :=
  max (|log x - log y| - δ * quartic v) 0

theorem exponential_cubic (hx : 0 ≤ x) : 1 + x^3/6 ≤ exp x := by
  have hh := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  linarith [sq_nonneg x]

def penalty (c A δ : ℝ) := 6 * (exp (A^2/δ) / c)

theorem penalty_pos (hc : 0 < c) (δ A : ℝ) : 0 < penalty c A δ := by
  unfold penalty
  positivity

theorem excess_ordered (hδ : 0 < δ) (hc : 0 < c) (hx : bell c A v ≤ x) (hxy : x ≤ y) :
    excess δ v x y ^ 3 ≤ penalty c A δ * |x-y| := by
  have hx' : 0 < x := lt_of_lt_of_le (mul_pos hc (exp_pos _)) hx
  have hy := hx'.trans_le hxy
  have hq := mul_nonneg hδ.le (quartic_nn v)
  have h₁ : exp (A*‖v‖^2) ≤ exp (δ*quartic v) * exp (A^2/δ) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (trade hδ A v)
  have h₂ : c ≤ exp (A*‖v‖^2) * x := by
    rw [bell,neg_mul,exp_neg,← div_eq_mul_inv] at hx
    exact (div_le_iff₀' (exp_pos _)).mp hx
  have h₃ : 1/x ≤ exp (δ*quartic v) * (exp (A^2/δ)/c) := by
    rw [← mul_div_assoc,one_div,inv_le_iff_one_le_mul₀ hx',div_mul_eq_mul_div,le_div_iff₀ hc,one_mul]
    exact h₂.trans (mul_le_mul_of_nonneg_right h₁ hx'.le)
  have h₄ : y/x ≤ exp (δ*quartic v) * (1 + exp (A^2/δ)/c * (y-x)) := by
    calc
      y/x = 1 + (1/x)*(y-x) := by field_simp; ring
      _ ≤ exp (δ*quartic v) + (exp (δ*quartic v)*(exp (A^2/δ)/c))*(y-x) :=
        add_le_add (one_le_exp_iff.mpr hq) (mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hxy))
      _ = _ := by ring
  rw [excess,abs_of_nonpos (sub_nonpos.mpr (log_le_log hx' hxy)),neg_sub,
    abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
  rcases le_total 0 (log y - log x - δ*quartic v) with hh|hh
  · rw [max_eq_left hh]
    have hn := exponential_cubic hh
    rw [exp_sub,exp_sub,exp_log hy,exp_log hx'] at hn
    have hh' := hn.trans ((div_le_iff₀' (exp_pos _)).mpr h₄)
    unfold penalty
    linarith only [hh']
  · rw [max_eq_right hh,zero_pow (by norm_num : 3 ≠ 0)]
    exact mul_nonneg (penalty_pos hc _ _).le (sub_nonneg.mpr hxy)

theorem excess_bound (hδ : 0 < δ) (hc : 0 < c)
    (hx : bell c A v ≤ x) (hy : bell c A v ≤ y) :
    excess δ v x y ^ 3 ≤ penalty c A δ * |x-y| := by
  rcases le_total x y with h|h
  · exact excess_ordered hδ hc hx h
  rw [show excess δ v x y = excess δ v y x by unfold excess; rw [abs_sub_comm],
    abs_sub_comm]
  exact excess_ordered hδ hc hy h

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
