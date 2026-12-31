import FengWangKac.BoltzmannPowerWeightScheme

/-! # Physical lower semicontinuity with polynomially growing multipliers -/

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
namespace PolynomialLimit

open Fisher Fisher.PowerWeight
open Appendix.ClassicalUpgrade
variable {S : Scheme b γ f}
variable (j₀ : ℕ)

def multiplier (v : Velocity) := bracket v^(j₀+1)

theorem positive (v : Velocity) : 0 < multiplier j₀ v := pow_pos (bracket_pos _) _

theorem measurable : Measurable (multiplier j₀) := by
  unfold multiplier bracket
  fun_prop

theorem identity (G : Velocity → Velocity) (v : Velocity) :
    ‖(multiplier j₀ • G) v‖^2 = bracket v^(2*(j₀+1)) * ‖G v‖^2 := by
  change ‖multiplier j₀ v • G v‖^2 = _
  rw [norm_smul,Real.norm_of_nonneg (positive j₀ v).le,mul_pow,multiplier,
    ← pow_mul,Nat.mul_comm (j₀+1)]

theorem smooth_value (hf : LogSlice f c C a A L) :
    squareIntegral volume (multiplier j₀ • halfGradient f) = ENNReal.ofReal (info j₀ f) := by
  have hs (v) : ‖(multiplier j₀ • halfGradient f) v‖^2 =
      4 * (PowerWeight.weight j₀ v * energyDensity (amplitude f) v) := by
    rw [identity,half_square hf,PowerWeight.weight_bracket]
    ring
  unfold squareIntegral info
  simp_rw [hs]
  rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
    ((weighted_energy_int j₀ hf).const_mul 4) (ae_of_all _ fun v =>
      mul_nonneg (by norm_num) (mul_nonneg (PowerWeight.weight_pos j₀ v).le (sq_nonneg _)))]

theorem information_lsc (h : S.Limit φ u) (ht : 0 ≤ t) :
    squareIntegral volume (multiplier j₀ • canonical (u t)) ≤
      liminf (fun n => ENNReal.ofReal (info j₀ (S.path (φ n) t))) atTop := by
  have he (n) : squareIntegral volume (multiplier j₀ • S.gradients φ t n) =
      ENNReal.ofReal (info j₀ (S.path (φ n) t)) := by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
    exact smooth_value j₀ hf
  simp_rw [← he]
  exact WeightedLimit.lower h ht (measurable j₀) (fun v => (positive j₀ v).le)

theorem fisher (h : S.Limit φ u) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc 0 T,
      Expected volume (fun v => bracket v^j₀ * ‖canonical (u t) v‖^2) B := by
  obtain ⟨B,hB,hb⟩ := weighted_info j₀ S T
  refine ⟨B,hB,fun t ht => ?_⟩
  have hh := (information_lsc j₀ h ht.1).trans (liminf_le_of_frequently_le
    (Frequently.of_forall fun n => ENNReal.ofReal_le_ofReal (hb (φ n) t ht)))
  have hg := (h.canonical_slice ht.1).measurable
  have hm : Measurable (multiplier j₀ • canonical (u t)) := (measurable j₀).smul hg
  refine (WeightedLimit.expected_square hm hB.le hh).mono
    (by unfold bracket; fun_prop) (fun v => mul_nonneg
      (pow_nonneg (bracket_pos v).le _) (sq_nonneg _)) (fun v => ?_)
  rw [identity]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (bracket_ge_one v) (by omega)) (sq_nonneg _)

end PolynomialLimit
end Continuation.Viscosity
end FengWangKac.Boltzmann
