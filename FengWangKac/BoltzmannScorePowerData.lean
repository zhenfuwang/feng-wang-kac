import FengWangKac.BoltzmannScorePowerScale
import FengWangKac.BoltzmannWeightedCapTail

/-! # Lower score moments and integrability before absorption -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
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

def data (k : ℕ) (f : Velocity → ℝ) (x : Velocity) :=
  Relaxation.weight (2*((k+5)+1)) f x + Relaxation.weight (2*((k+5)+1)) (FisherAt f) x

theorem data_nn (hf : PositiveDensity f) (k : ℕ) (x : Velocity) :
    0 ≤ data k f x := add_nonneg (Relaxation.weight_nonneg hf _ x)
      (mul_nonneg (pow_nonneg (bracket_pos x).le _) (fisherAt_pos hf _))

theorem data_bound (hf : LogSlice f c C a A L) (k : ℕ) :
    Expected volume (data k f) (Relaxation.moment (2*((k+5)+1)) f + PowerWeight.info (k+5) f) := by
  have h : Expected volume (Relaxation.weight (2*((k+5)+1)) f)
      (Relaxation.moment (2*((k+5)+1)) f) :=
    ⟨Relaxation.weight_int hf (by omega),le_rfl⟩
  exact h.add (Nested.Endpoint.Polynomial.weighted_score (k+5) hf le_rfl)

theorem linear (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1) (hz : 0 ≤ Z)
    (hK : 0 ≤ K) (hx : 1 ≤ X) (h : Z ≤ K*X) :
    Z^ν₀ ≤ (1+K)*X := by
  rcases le_total Z 1 with ha|ha
  · exact (Real.rpow_le_one hz ha hn).trans (one_le_mul_of_one_le_of_one_le
      (by linarith) hx)
  exact (Real.rpow_le_self_of_one_le ha hu).trans
    (h.trans (by linarith only [hx]))

theorem low (hf : PositiveDensity f) (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1) (hK : 0 ≤ K)
    (h : magnitude f x ≤ K * bracket x) (k : ℕ) :
    target k ν₀ f x ≤ (1+K) * data k f x := by
  have ht := linear hn hu (show 0 ≤ magnitude f x from norm_nonneg _) hK (bracket_ge_one x) h
  have hb := bracket_pos x
  have hp := hf.pos x
  have hq : target k ν₀ f x = bracket x ^ k * FisherAt f x * magnitude f x ^ ν₀ := by
    unfold target FisherAt magnitude
    ring
  rw [hq]
  refine (mul_le_mul_of_nonneg_left ht (mul_nonneg (pow_nonneg hb.le k)
    (fisherAt_pos hf _))).trans ?_
  rw [show bracket x^k * FisherAt f x * ((1+K)*bracket x) =
      (1+K) * (bracket x^(k+1) * FisherAt f x) by rw [pow_succ]; ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (Relaxation.weight_nonneg hf _ _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one x) (by omega))
      (fisherAt_pos hf x))) (by positivity)

theorem target_int (hf : LogSlice f c C a A L) (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1) (k : ℕ) :
    Integrable (target k ν₀ f) := by
  have hL := hf.logControl.nonneg
  refine (((data_bound hf k).scale (by positivity : 0 ≤ 1+L)).mono
    (target_meas hf k ν₀) (target_nn hf.density k ν₀) (fun x => ?_)).integrable
  exact low hf.density hn hu hL (x := x) (by
    rw [magnitude,Fisher.score_norm]; exact hf.logControl.first x) k

theorem lower_order (hf : PositiveDensity f) (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1)
    (k : ℕ) (x : Velocity) :
    densityWeight k f x * magnitude f x ^ ν₀ ≤ data k f x := by
  have hz : 0 ≤ magnitude f x := norm_nonneg _
  have hh : magnitude f x ^ ν₀ ≤ 1 + magnitude f x ^ 2 := by
    rcases le_total (magnitude f x) 1 with ha|ha
    · exact (Real.rpow_le_one hz ha hn).trans (le_add_of_nonneg_right (sq_nonneg _))
    exact (Real.rpow_le_self_of_one_le ha hu).trans (by nlinarith)
  have he := mul_le_mul_of_nonneg_left hh (densityWeight_pos hf k x).le
  refine he.trans ?_
  unfold data Relaxation.weight densityWeight
  rw [← mul_add,mul_assoc (bracket x ^ _),show f x * (1 + magnitude f x ^ 2) =
      f x + FisherAt f x by rw [mul_add,mul_one]; rfl]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one x) (by omega))
    (add_nonneg (hf.pos _).le (fisherAt_pos hf _))

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
