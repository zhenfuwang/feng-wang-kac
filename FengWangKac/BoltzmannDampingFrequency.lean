import FengWangKac.BoltzmannDampingExponents
import FengWangKac.BoltzmannStabilityLoss

/-! # A weighted frequency estimate with the more singular integrable kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Damping

variable {γ₀ γ₁ γ₂ : ℝ}

theorem Split.weighted (h : Split γ₀ γ₁ n α) (hγ : VerySoft γ)
    (he : γ₀ ≤ γ) (v z : Velocity) :
    bracket v ^ (-γ) * ‖z‖^γ ≤
      8 * (bracket (v-z)^n + localPower γ₁ z) := by
  have hx := bracket_pos v
  have hy := bracket_pos (v-z)
  have ht := bracket_ge_one (v-z)
  have hd := bracket_le_dist_add v (v-z)
  rw [sub_sub_cancel] at hd
  have h₀ : 0 ≤ -γ := by linarith [hγ.2]
  have h₁ : -γ ≤ ((3:ℕ):ℝ) := by push_cast; linarith [hγ.1]
  have hk : (2*bracket (v-z))^(-γ) ≤ 8 * bracket (v-z)^3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2*bracket (v-z) by linarith)
      h₁).trans_eq ?_
    rw [Real.rpow_natCast]
    ring
  by_cases hr : ‖z‖ < 1
  · rw [localPower,indicator_of_mem (show ‖z‖ ∈ Iio (1:ℝ) from hr)]
    refine (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow hx.le (show bracket v ≤ 2*bracket (v-z) by linarith) h₀).trans hk)
      (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.local_bound hγ he ht (norm_nonneg _) hr) (by norm_num)
  have hr' : 1 ≤ ‖z‖ := le_of_not_gt hr
  have hz := zero_lt_one.trans_le hr'
  have hp : bracket v ≤ 2*bracket (v-z)*‖z‖ := by
    nlinarith only [ht,hr',hd,mul_le_mul_of_nonneg_left hr' hy.le,
      mul_le_mul_of_nonneg_right ht hz.le]
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hp h₀)
    (Real.rpow_nonneg hz.le γ)).trans ?_
  rw [Real.mul_rpow (by positivity) hz.le,mul_assoc,← Real.rpow_add hz,
    neg_add_cancel,Real.rpow_zero,mul_one]
  exact hk.trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ ht h.degree).trans (le_add_of_nonneg_right (localPower_nonneg _ _)))
    (by norm_num))

theorem local_sub (hN : 0 < K) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hM : X ≤ M) (hC : Y ≤ C) (γ₁ : ℝ) (z : Velocity) :
    localPower γ₁ z * X ≤ C * localPower γ₁ z +
      K * |X-Y| + M * Stability.surplus γ₁ K z := by
  have hc := hy.trans hC
  have hm := hx.trans hM
  have hs := Stability.surplus_nonneg γ₁ K z
  have hj := localPower_nonneg γ₁ z
  have hb : localPower γ₁ z ≤ K + Stability.surplus γ₁ K z :=
    sub_le_iff_le_add'.mp (le_max_left _ _)
  rcases le_total X Y with h|h
  · have hh := mul_le_mul_of_nonneg_right (h.trans hC) hj
    linarith only [hh,mul_nonneg hN.le (abs_nonneg (X-Y)),mul_nonneg hm hs]
  have h₁ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)
  have h₂ := mul_le_mul_of_nonneg_right (show X-Y ≤ M by linarith) hs
  have h₃ := mul_le_mul_of_nonneg_right hC hj
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [h₁,h₂,h₃]

end Damping
end Continuation
end FengWangKac.Boltzmann
