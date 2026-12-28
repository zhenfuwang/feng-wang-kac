import FengWangKac.BoltzmannContinuationLoss
import FengWangKac.BoltzmannSpreadDilation

/-! # Clipping the incoming and deflected densities in the gain integral -/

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

theorem clip (hM : 0 < M) (hR : 0 < R) (hY : 0 ≤ Y)
    (hZ : z₀ ∈ Icc 0 M) (hW : 0 ≤ x₀) (hU : 0 ≤ U) (h : X ≤ R → x₀ ≤ U) :
    x₀*Y ≤ (2*U/M)*((M-z₀)*Y) +
      (1/R^2) * (x₀*(X^2*Y) + x₀*Y^3) + (8*R/M^3) * (x₀*z₀^3) := by
  have hz := hZ.1
  have hd := sub_nonneg.mpr hZ.2
  have ha : 0 ≤ (2*U/M)*((M-z₀)*Y) := by positivity
  have hb : 0 ≤ (1/R^2) * (x₀*(X^2*Y) + x₀*Y^3) := by positivity
  have hc : 0 ≤ (8*R/M^3) * (x₀*z₀^3) := by positivity
  by_cases hh : X ≤ R ∧ Y ≤ R
  · by_cases he : z₀ ≤ M/2
    · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ hb) hc
      rw [div_mul_eq_mul_div,le_div_iff₀ hM]
      have hi := mul_le_mul (h hh.1) (show M ≤ 2*(M-z₀) by linarith) hM.le hU
      linarith only [mul_le_mul_of_nonneg_right hi hY]
    · refine le_add_of_nonneg_of_le (add_nonneg ha hb) ?_
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      have hi := mul_le_mul hh.2 (pow_le_pow_left₀ hM.le
        (show M ≤ 2*z₀ by linarith) 3) (by positivity) hR.le
      linarith only [mul_le_mul_of_nonneg_left hi hW]
  · refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le ha ?_) hc
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he : R^2 ≤ X^2 + Y^2 := by
      rcases not_and_or.mp hh with hx|hy
      · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hR.le (le_of_not_ge hx) _) (sq_nonneg _)
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ hR.le (le_of_not_ge hy) _)
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hW hY)]

theorem clip_weight (hγ : VerySoft γ) (hR : 0 < R) (v : Velocity) (x : Spin)
    (hx : bracket (partner v x) ≤ R) :
    Spread.weight γ x ≤ (1+R)^3 * bracket v^3 := by
  have he : |x.1| ≤ (1+R)*bracket v := by
    have hi := norm_sub_le v (partner v x)
    rw [partner,sub_sub_cancel,spoke_norm] at hi
    change |x.1| ≤ ‖v‖ + ‖partner v x‖ at hi
    linarith only [hi,norm_le_bracket v,norm_le_bracket (partner v x),hx,
      mul_le_mul_of_nonneg_left (bracket_ge_one v) hR.le]
  have ho : 1 ≤ (1+R)*bracket v :=
    one_le_mul_of_one_le_of_one_le (by linarith) (bracket_ge_one v)
  rw [← mul_pow,← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (abs_nonneg _) he (by linarith [hγ.2] : 0 ≤ -γ)).trans
    (Real.rpow_le_rpow_of_exponent_le ho (by push_cast; linarith [hγ.1]))

end Continuation

end FengWangKac.Boltzmann
