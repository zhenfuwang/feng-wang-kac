import FengWangKac.BoltzmannWeightedCapHardy
import FengWangKac.BoltzmannPowerWeightPotential

/-! # Polynomial control of the fixed-radius errors -/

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

theorem weighted_score (hf : LogSlice f c C a A L) (h : PowerWeight.info j₀ f ≤ B) :
    Expected volume (Relaxation.weight (2*(j₀+1)) (FisherAt f)) B := by
  have he : Relaxation.weight (2*(j₀+1)) (FisherAt f) =
      fun v => 4*(PowerWeight.weight j₀ v * energyDensity (amplitude f) v) := by
    funext v
    rw [Relaxation.weight,fisherAt_eq hf,PowerWeight.weight_bracket,mul_left_comm]
  rw [he]
  refine ⟨(PowerWeight.weighted_energy_int j₀ hf).const_mul _,?_⟩
  rw [integral_const_mul]
  exact h

theorem trim_bound (h : Expected volume (Relaxation.weight n g) B)
    (hg : ∀ v, 0 ≤ g v) (hi : Integrable g) (hn : j₀ ≤ n) (x : Velocity) :
    bracket x^j₀ * (∫ v, trim x g v) ≤ 3^j₀ * B := by
  rw [← integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ (3:ℝ)^j₀))
  rw [← integral_const_mul]
  refine integral_mono ((trim_int hi x).const_mul _) (h.integrable.const_mul _) fun v => ?_
  have hp := bracket_pos v
  have hv := hg v
  unfold trim Relaxation.weight
  by_cases hx : v ∈ closedBall x 2
  · rw [indicator_of_mem hx,← mul_assoc]
    have he := mem_closedBall.mp hx
    rw [dist_comm,dist_eq_norm] at he
    have hh : bracket x ≤ 3 * bracket v := by
      linarith only [bracket_le_dist_add x v,bracket_ge_one v,he]
    refine mul_le_mul_of_nonneg_right ?_ hv
    refine (pow_le_pow_left₀ (bracket_pos x).le hh _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (bracket_ge_one v) hn) (by positivity)
  rw [indicator_of_notMem hx,mul_zero]
  positivity

theorem trim_total (hg : ∀ v, 0 ≤ g v) (hi : Integrable g) (hν : 0 < ν₀)
    (hs : 0 < s) (x : Velocity) (n : ℕ) :
    total (trim x g) x ν₀ (scale s n) ≤
      s^(-ν₀)*(∫ v, trim x g v) + (2:ℝ)^ν₀ * powerSum g x ν₀ s n := by
  refine (profiles (trim_nn hg x) (trim_int hi x) hν hs x n).2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (scale_pos hs i).le _)
  exact integral_mono (trim_int hi x).integrableOn hi.integrableOn
    (indicator_le_self' (fun _ _ => hg _))

theorem initial_cost {L₀ : ℕ} (hA : 1 ≤ A) (hu : ν₀ < 1)
    (h : Expected volume (Relaxation.weight n g) B)
    (hg : ∀ v, 0 ≤ g v) (hi : Integrable g) (hn : j₀+L₀ ≤ n) (x : Velocity) :
    bracket x^j₀ * (((A*bracket x^L₀)⁻¹)^(-ν₀)*(∫ v, trim x g v)) ≤
      A * (3^(j₀+L₀) * B) := by
  have hp := bracket_pos x
  have ha := zero_lt_one.trans_le hA
  have hh := trim_bound (j₀+L₀) h hg hi hn x
  have ht : 0 ≤ ∫ v, trim x g v := integral_nonneg (trim_nn hg x)
  have he : ((A*bracket x^L₀)⁻¹)^(-ν₀) ≤ A*bracket x^L₀ := by
    rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hA
      (one_le_pow₀ (bracket_ge_one x))) hu.le).trans_eq (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he ht)
    (pow_nonneg hp.le _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh ha.le)
  rw [pow_add]
  ring

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
