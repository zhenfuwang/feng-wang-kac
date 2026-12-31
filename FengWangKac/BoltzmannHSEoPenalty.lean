import FengWangKac.BoltzmannHSEoParameters

/-! # Failure of angular damping forces a high dissipation cost -/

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

def toll (R P : ℝ) := 64*R*P*(Morrey.span R)^3

theorem toll_pos (hR : 0 < R) (hP : 0 < P) : 0 < toll R P := by
  have := zero_lt_one.trans_le (Morrey.span_one hR)
  unfold toll
  positivity

theorem expensive (H : Balance γ₀ ν₀ σ k) (hX : 1 ≤ X) (hM : 0 < M)
    (hR : 0 < R) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    (h : M*(M^(-k))^3 ≤
      64*R*(P*X^22*J*(Morrey.span R*X*M^(-k))^(2+ν₀))) :
    M^(ν₀*k)/X^3 ≤ toll R P * X^22 * J * M^(σ*k) := by
  have hS := Morrey.span_one hR
  have hn := one_le_mul_of_one_le_of_one_le hS hX
  have hx := zero_lt_one.trans_le hX
  have hu := Real.rpow_le_rpow_of_exponent_le hn
    (show 2+ν₀ ≤ ((3:ℕ):ℝ) by push_cast; linarith [H.angle.2])
  rw [Real.rpow_natCast] at hu
  rw [H.lower_scale hM,Real.mul_rpow (zero_le_one.trans hn) (by positivity)] at h
  have hh : M^((ν₀-σ)*k) ≤ toll R P * X^22 * J * X^3 := by
    rw [← mul_le_mul_iff_right₀ (show 0 < (M^(-k))^(2+ν₀) by positivity)]
    refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)) (by positivity)).trans_eq ?_)
    unfold toll
    ring
  rw [div_le_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_right hh (show 0 ≤ M^(σ*k) by positivity)
  rw [← Real.rpow_add hM,show (ν₀-σ)*k+σ*k = ν₀*k by ring] at ht
  exact ht.trans_eq (by ring)

def drain (R l ν : ℝ) := bandCost l 1 ν * damping R

theorem drain_pos (hR : 0 < R) (hl : 0 < l) (ν : ℝ) : 0 < drain R l ν :=
  mul_pos (bandCost_pos hl zero_lt_one _) (damping_pos hR)


end FengWangKac.Boltzmann.Continuation.Partial
