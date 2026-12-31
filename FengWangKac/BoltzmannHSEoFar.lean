import FengWangKac.BoltzmannHSEoModerate
import FengWangKac.BoltzmannHSUjBalance
import FengWangKac.BoltzmannHSLmPriceBound

/-! # Quadratic damping from recoil at high speeds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

theorem fast_index (hα : 0 < α) (hν : 0 < ν₀) :
    ∃ j : ℕ, 0 < j ∧ 2 ≤ α*j ∧ 3+2/α ≤ j*ν₀ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max (2/α) ((3+2/α)/ν₀))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hj
  have h := (div_lt_iff₀ hα).mp h₁
  exact ⟨j,Nat.pos_of_ne_zero fun e => by norm_num [e] at h,
    by rw [mul_comm]; exact h.le,((div_lt_iff₀ hν).mp h₂).le⟩

theorem fast_power (hα : 0 < α) (hν : 0 < ν₀)
    (hM : 1 ≤ M) (hX : 1 ≤ X) (hv : M^α ≤ X) (hj : 3+2/α ≤ j*ν₀) :
    X^3*M^2 ≤ (M*X^j)^ν₀ := by
  have h₀ := zero_lt_one.trans_le hM
  have h₁ := zero_lt_one.trans_le hX
  have hh : M^2 ≤ X^(2/α) := by
    have ht := Real.rpow_le_rpow (Real.rpow_nonneg h₀.le _) hv
      (show 0 ≤ 2/α by positivity)
    rw [← Real.rpow_mul h₀.le,mul_div_cancel₀ _ hα.ne',Real.rpow_two] at ht
    exact ht
  rw [Real.mul_rpow h₀.le (by positivity),← Real.rpow_natCast_mul h₁.le]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    (le_trans ?_ (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hM hν.le)))
  rw [← Real.rpow_natCast,← Real.rpow_add h₁]
  exact Real.rpow_le_rpow_of_exponent_le hX (by push_cast; exact hj)

theorem fast_balance (hα : 0 < α) (hν : 0 < ν₀) (hq : q < 1)
    (hM : 1 ≤ M) (hX : 1 ≤ X) (hv : M^α ≤ X) (hj : 3+2/α ≤ j*ν₀)
    (hY : 0 < Y) (hc : 0 < c) (hd : 0 < d)
    (hh : (4*K*Y+2)/(c*d) ≤ M) (hl : L ≤ M*K)
    (ht : 2*Z ≤ 4*(M*L)*Y - (c*(M*X^j)^ν₀)*(d*M/X^3)) :
    Z ≤ -M^(1+q) := by
  have h₀ := zero_lt_one.trans_le hM
  have h₁ := zero_lt_one.trans_le hX
  have he : M^(1+q) ≤ M^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have hy : (4*K*Y+2)*M^2 ≤ (c*(M*X^j)^ν₀)*(d*M/X^3) := by
    have h := fast_power hα hν hM hX hv hj
    calc
      _ ≤ M*(c*d)*M^2 := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mp hh) (by positivity)
      _ = c*(X^3*M^2)*(d*M/X^3) := by field_simp
      _ ≤ _ := by gcongr
  linarith only [he,ht,hy,mul_le_mul_of_nonneg_left hl (show 0 ≤ M*Y by positivity)]


end FengWangKac.Boltzmann.Continuation.Partial
