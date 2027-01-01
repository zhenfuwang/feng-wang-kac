import FengWangKac.BoltzmannScoreSobolevRoot
import FengWangKac.BoltzmannScoreSobolevCompact

/-! # Uniform bounds for the derivatives of compact truncations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScoreSobolev
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow
open ScorePower
open scoped NNReal

def order (k : ℕ) := 2*(k+1)*3

theorem order_pos (k : ℕ) : 0 < order k := by unfold order; omega

theorem between (hf : PositiveDensity f) (hp : 1 ≤ p) (hu : p ≤ 3) (k : ℕ) (v : Velocity) :
    Relaxation.weight k f v ≤ weighted k p f v ^ p ∧
      weighted k p f v ^ p ≤ Relaxation.weight (order k) f v := by
  have hw := PowerWeight.weight_pos k v
  have hv := hf.pos v
  have hh : 1 ≤ PowerWeight.weight k v := by
    rw [PowerWeight.weight_bracket]
    exact one_le_pow₀ (bracket_ge_one _)
  rw [weighted,Pi.mul_apply,Real.mul_rpow hw.le (root_pos p f v).le,
    root_power hf (zero_lt_one.trans_le hp)]
  constructor
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ (Real.self_le_rpow_of_one_le hh hp)) hv.le
    rw [PowerWeight.weight_bracket]
    exact pow_le_pow_right₀ (bracket_ge_one _) (by omega)
  refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hh hu).trans ?_) hv.le
  rw [Real.rpow_ofNat,PowerWeight.weight_bracket,← pow_mul]
  exact le_rfl

theorem sum_bound (hp : 0 ≤ p) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (X+Y)^p ≤ (2:ℝ)^p*(X^p+Y^p) := by
  rcases le_total Y X with h|h
  · refine (Real.rpow_le_rpow (add_nonneg hx hy) (show X+Y ≤ 2*X by linarith) hp).trans ?_
    rw [Real.mul_rpow (by norm_num) hx]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine (Real.rpow_le_rpow (add_nonneg hx hy) (show X+Y ≤ 2*Y by linarith) hp).trans ?_
  rw [Real.mul_rpow (by norm_num) hy]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

def loadFactor (k : ℕ) (ν₀ B : ℝ) := (2*PowerWeight.degree k+B)^(2+ν₀)

theorem loadFactor_nn (k : ℕ) (ν₀ : ℝ) (hB : 0 ≤ B) :
    0 ≤ loadFactor k ν₀ B := by
  have := PowerWeight.degree_pos k
  unfold loadFactor
  positivity

theorem energy (hf : LogSlice f c C a A L) (hn : 0 < ν₀) (hu : ν₀ < 1)
    (hB : 0 ≤ B) (hb : ∀ R : ℝ, 0 < R → ∀ v : Velocity, ‖fderiv ℝ (fluxCutoff R) v‖ ≤ B)
    (k n : ℕ) (v : Velocity) :
    ‖fderiv ℝ (truncated n (weighted k (2+ν₀) f)) v‖^(2+ν₀) ≤
      (2:ℝ)^(2+ν₀)*(ScorePower.target (order k) ν₀ f v + loadFactor k ν₀ B * Relaxation.weight (order k) f v) := by
  have hp : 1 ≤ 2+ν₀ := by linarith
  have hd := PowerWeight.degree_pos k
  have hz : 0 ≤ magnitude f v := norm_nonneg _
  have hh : 0 ≤ 2*PowerWeight.degree k+B := by positivity
  refine (Real.rpow_le_rpow (norm_nonneg _) (cut_deriv hf hp hb k n v)
    (zero_le_one.trans hp)).trans ?_
  rw [Real.mul_rpow (weighted_pos k _ f v).le (add_nonneg hz hh)]
  refine (mul_le_mul (between hf.density hp (by linarith) k v).2
    (sum_bound (zero_le_one.trans hp) hz hh) (by positivity)
    (Relaxation.weight_nonneg hf.density _ _)).trans ?_
  rw [Real.rpow_add_of_nonneg hz (by norm_num) hn.le,Real.rpow_two]
  unfold Relaxation.weight ScorePower.target loadFactor
  exact le_of_eq (by ring)

end ScoreSobolev
end FengWangKac.Boltzmann.Continuation.Viscosity
