import FengWangKac.BoltzmannHSEmBudget

/-! # Integrating the two-radius inequality over speeds and centers -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem TwoCapBound.shell (h : TwoCapBound b ν₀ K) (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hr : 0 < r) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (v₀ : Velocity) (E : ℝ) (S : Shell) :
    shellMass (inside f v₀ (δ^2) r E) S ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (δ^ν₀ * (E^γ)⁻¹) * lossOn b γ f S +
        shellMass (Two.remainder f v₀ δ r E) S) := by
  by_cases hS : (S.2:ℝ) ∈ Icc r E
  · unfold shellMass
    simp_rw [inside_eq f v₀ (δ^2) hS]
    apply (h hf δ hδ S v₀).trans
    apply mul_le_mul_left'
    apply add_le_add
    · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hδ.1.le _),mul_assoc]
      exact mul_le_mul_left' (restore_speed hγ hS.2 _ _) _
    exact lintegral_mono fun e =>
      ENNReal.ofReal_le_ofReal (Two.rest_bound hf.density hδ.1 hr hS v₀ e)
  rw [inside_zero f v₀ (δ^2) hS]
  exact bot_le

theorem TwoCapBound.integrated (h : TwoCapBound b ν₀ K) (hK : 0 ≤ K)
    (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hr : 0 < r) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (v₀ : Velocity) (hE : 0 < E) :
    (∫ p, inside f v₀ (δ^2) r E p) ≤ K *
      (δ^ν₀ * (E^γ)⁻¹ * Center.diss b γ f + ∫ p, Two.remainder f v₀ δ r E p) := by
  have hi := inside_meas hf v₀ (δ^2) r E
  have ho := Two.remainder_meas hf v₀ δ r E
  have hx := lintegral_mono (μ := shells) (h.shell hf hγ hr hδ v₀ E)
  rw [shellMass_integral hi (inside_int hf _ _ _ _) (inside_pos hf.density _ _ _ _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ (shellMass_meas ho),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lossOn_integral hf hb hγ,
    shellMass_integral ho (Two.remainder_int hf _ _ _ _) (Two.remainder_pos hf.density _ hδ.1 _ _)] at hx
  have h₁ : 0 ≤ ∫ p, Two.remainder f v₀ δ r E p := integral_nonneg (Two.remainder_pos hf.density _ hδ.1 _ _)
  have h₂ := Center.diss_nonneg b γ hf.density
  have h₃ : 0 ≤ δ^ν₀ * (E^γ)⁻¹ := mul_nonneg (Real.rpow_nonneg hδ.1.le _) (by positivity)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_add (mul_nonneg h₃ h₂) h₁,ENNReal.ofReal_mul h₃]
  exact hx

end Fisher.LocalCap
end FengWangKac.Boltzmann
