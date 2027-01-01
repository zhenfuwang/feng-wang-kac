import FengWangKac.BoltzmannWeightedCapStacks
import FengWangKac.BoltzmannWeightedCapTail

/-! # Local endpoint potentials for the density and the Fisher integrand -/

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


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

open Clipped

theorem local_fisher {L₀ : ℕ} (hν : 0 < ν₀) (hu : ν₀ < 1)
    (hf : LogSlice f c C a A L) (hA : 1 ≤ M)
    (hi : PowerWeight.info (j₀+L₀) f ≤ I)
    (h : bracket x^j₀ * powerSum (FisherAt f) x ν₀ (M*bracket x^L₀)⁻¹ n ≤ R) :
    bracket x^j₀ * total (trim x (FisherAt f)) x ν₀ (scale (M*bracket x^L₀)⁻¹ n) ≤
      M*(3^(j₀+L₀) * I) + 2^ν₀*R := by
  have hm := zero_lt_one.trans_le hA
  have hx := bracket_pos x
  have hs : 0 < (M*bracket x^L₀)⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left
    (trim_total (fisherAt_pos hf.density) (fisherAt_int hf) hν hs x n)
    (pow_nonneg hx.le _)).trans ?_
  rw [mul_add,mul_left_comm (bracket x^j₀) ((2:ℝ)^ν₀)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  exact initial_cost j₀ hA hu (weighted_score _ hf hi) (fisherAt_pos hf.density)
    (fisherAt_int hf) (by omega) x

theorem local_mass (hg : Cutoff g x K) (hν : 0 < ν₀) (hu : ν₀ < 1)
    (hf : LogSlice f c C a A L) (hr : 0 < r)
    (hm : Expected volume (Relaxation.weight (j₀+1) f) M)
    (h : bracket x^j₀ * total (trim x (FisherAt f)) x ν₀ r ≤ R) :
    bracket x^j₀ * total (unit x f) x (2+ν₀) r ≤ (slack ((2+ν₀)/2))⁻¹ *
      (K*(3^j₀*M)+(slack ((2+ν₀)/2))⁻¹ * R) := by
  have hh := trim_bound j₀ hm (fun v => (hf.density.pos v).le)
    hf.density.integrable (Nat.le_succ _) x
  have hp := bracket_pos x
  have hs := slack_pos (show 2*((2+ν₀)/2)<3 by linarith)
  refine (mul_le_mul_of_nonneg_left (hg.hardy hf hr hν hu) (pow_nonneg hp.le _)).trans ?_
  rw [mul_left_comm (bracket x^j₀),mul_add,mul_left_comm (bracket x^j₀) K,
    mul_left_comm (bracket x^j₀) (slack ((2+ν₀)/2))⁻¹]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hh hg.nonneg) (mul_le_mul_of_nonneg_left h
      (inv_nonneg.mpr hs.le))) (inv_nonneg.mpr hs.le)

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
