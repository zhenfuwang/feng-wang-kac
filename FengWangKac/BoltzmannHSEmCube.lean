import FengWangKac.BoltzmannHSEmDivergence

/-! # Small cubic mass on a scale slightly larger than the inverse height -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

namespace Moderate
open Fisher.LocalCap

variable {i : Fin 3} {v₀ : Velocity} {P Q I J H Y m : ℝ}

theorem root_ratio (hr : 0 < r) (J : ℝ) (hJ : 0 < J) :
    r^(5/2:ℝ) * (√(r*J^8))⁻¹ = r^2 / J^4 := by
  have h₁ : √(J^8) = J^4 := by
    rw [show J^8 = (J^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have h₂ : r^(5/2:ℝ) = r^2 * √r := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_two,← Real.rpow_add hr]
    norm_num
  rw [Real.sqrt_mul hr.le,h₁,h₂]
  field_simp

theorem match_scale (hM : 0 < M) (hJ : 0 < J) (K B P : ℝ) :
    M^2 * (factor * (J/M)^(5/2:ℝ) *
      totalCost K B (P/J^40) ((J/M*J^8) * J^20)⁻¹ (J/M) (J/M*J^8)) =
      factor * ((Two.ballCost B + P)/J^10 + (K + remoteCost + B)/J^2) := by
  have hr := div_pos hJ hM
  have he : (J/M)^(5/2:ℝ) * (J/M)^(-3/2:ℝ) = J/M := by
    rw [← Real.rpow_add hr]
    norm_num
  unfold totalCost
  rw [mul_assoc factor,mul_add,← mul_assoc,← mul_assoc ((J/M)^(5/2:ℝ)),he,
    ← mul_assoc ((J/M)^(5/2:ℝ)),root_ratio hr J hJ]
  field_simp

def cubicPrice (K B P : ℝ) := factor * ((Two.ballCost B + P) + (K + remoteCost + B))

theorem localized_cube (hf : LogSlice f c C a A L)
    (hB : Expected volume (fun w => f w^3) B) (hi : Fisher.information f ≤ K)
    (hM : 0 < M) (hm : ∀ w, f w ≤ M) (hJ : 1 ≤ J) (hp : 0 < P)
    (hl : (∫ w in closedBall v (J/M*J^8), FisherAt f w) ≤ P/J^40) :
    (∫ w in closedBall v (J/M), f w^3) ≤ cubicPrice K B P / J^2 := by
  have hj := zero_lt_one.trans_le hJ
  have hc := mass_estimate hf hB hi (show 0 < ((J/M*J^8)*J^20)⁻¹ by positivity)
    (show 0 < J/M by positivity) (by positivity) hl
  have hm₂ := mul_le_mul_of_nonneg_left hc (sq_nonneg M)
  rw [match_scale hM hj] at hm₂
  refine le_trans ?_ (hm₂.trans ?_)
  · rw [← integral_const_mul]
    refine integral_mono hB.integrable.integrableOn
      (hf.density.integrable.integrableOn.const_mul _) (fun w => ?_)
    have hp' := hf.density.pos w
    rw [pow_succ]
    gcongr
    exact hm w
  have h₀ := Two.ballCost_pos B
  have h₁ := factor_pos
  rw [cubicPrice,mul_div_assoc,add_div (Two.ballCost B + P) (K + remoteCost + B)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hJ (by decide))) le_rfl) h₁.le

end Moderate


end FengWangKac.Boltzmann.Continuation.Critical
