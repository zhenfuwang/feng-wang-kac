import FengWangKac.BoltzmannWeightedRieszHardy

/-! # Polynomial absorption of the center loss without sacrificing the time exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}
namespace WeightedPotentials

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}
variable {j₀ : ℕ} {X₀ Y₀ μ θ σ χ P₀ D₀ : ℝ}
variable {F G : Velocity → ℝ} {x₀ : Velocity}
variable {d₀ : ℝ → ℝ}

theorem order (j : ℕ) (hθ : θ < 1) :
    ∃ k : ℕ, (j:ℝ)+22 ≤ (k:ℝ)*(1-θ) := by
  have hh := sub_pos.mpr hθ
  obtain ⟨k,hk⟩ := exists_nat_ge (((j:ℝ)+22)/(1-θ))
  exact ⟨k,(div_le_iff₀ hh).mp hk⟩

theorem split_scalar (hθ : θ ∈ Ioo (0:ℝ) 1) (hX : 1 ≤ X₀)
    (hm : 1 ≤ M) (hz : 0 ≤ Y₀) (hnear : 1 < Y₀ → M ≤ 2*X₀)
    (hk : (j:ℝ)+22 ≤ (k:ℝ)*(1-θ)) :
    X₀^j * Y₀^θ ≤ X₀^(j+k) + 2^22 / M^22 * Y₀ := by
  have hx := zero_lt_one.trans_le hX
  have hM := zero_lt_one.trans_le hm
  rcases le_or_gt Y₀ (X₀^k) with hl|hl
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hz hl hθ.1.le).trans
      (Real.rpow_le_self_of_one_le (one_le_pow₀ hX) hθ.2.le)) (pow_nonneg hx.le _)
  have hy := (one_le_pow₀ hX).trans_lt hl
  have h₁ : X₀^j * X₀^22 ≤ Y₀^(1-θ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (pow_nonneg hx.le _) hl.le (sub_nonneg.mpr hθ.2.le))
    rw [← pow_add,← Real.rpow_natCast_mul hx.le,← Real.rpow_natCast X₀ (j+22)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    push_cast
    exact hk
  have h₂ := pow_le_pow_left₀ hM.le (hnear hy) 22
  rw [mul_pow] at h₂
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hM _)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ X₀^j * Y₀^θ by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2^22*Y₀^θ by positivity)
  have he : Y₀^(1-θ) * Y₀^θ = Y₀ := by
    rw [← Real.rpow_add (zero_lt_one.trans hy),sub_add_cancel,Real.rpow_one]
  linarith only [h₃,h₄,congrArg (fun z => 2^22*z) he]

end WeightedPotentials
end Continuation.Viscosity
end FengWangKac.Boltzmann
