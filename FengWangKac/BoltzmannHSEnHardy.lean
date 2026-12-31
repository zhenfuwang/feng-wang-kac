import FengWangKac.BoltzmannHSEnPotential
import FengWangKac.BoltzmannHSEmProbe

/-! # A weighted Hardy test for the localized Fisher information -/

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


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

open Clipped Higher
variable {i : Fin 3}

def bill (f : Velocity → ℝ) (P r : ℝ) (x : Velocity) (i : Fin 3) (v : Velocity) :=
  Clipped.flux f (probe i P r x) (basis i) v +
    (slack P)⁻¹ * weighted (FisherAt f) x (P-1) r v

theorem scalar (hA : 0 < A) (s : ℝ) : s ≤ A + A⁻¹ * s^2 := by
  rw [← mul_le_mul_iff_right₀ hA,mul_add,← mul_assoc,mul_inv_cancel₀ hA.ne',one_mul]
  linarith only [sq_nonneg (A-s),sq_nonneg A,sq_nonneg s]

theorem weighted_probe (hr : 0 < r) (hu : 2*P < 3) (s : ℝ) (v : Velocity) (i : Fin 3) :
    s * |Clipped.projection i v| * inverse P r v ≤ slack P * inverse P r v +
      (slack P)⁻¹ * (s^2 * inverse (P-1) r v) := by
  have hs := slack_pos hu
  have h₁ := mul_le_mul_of_nonneg_right (scalar hs (s * |Clipped.projection i v|))
    (inverse_pos hr P v).le
  rw [add_mul,mul_pow,sq_abs] at h₁
  refine h₁.trans (add_le_add le_rfl ?_)
  have h₂ : inverse (P-1) r v = Clipped.radius r v * inverse P r v := by
    rw [inverse,inverse,show -(P-1) = 1+ -P by ring,
      Real.rpow_add (radius_pos hr _),Real.rpow_one]
  rw [h₂,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (projection_sq i v r) (inverse_pos hr _ _).le)
      (sq_nonneg _)) (by positivity)

theorem bill_bound (hf : LogSlice f c C a A L) (hr : 0 < r)
    (hu : 2*P < 3) (x : Velocity) (i : Fin 3) (v : Velocity) :
    f v * (fderiv ℝ (probe i P r x) v (basis i) - slack P * inverse P r (v-x)) ≤
      bill f P r x i v := by
  have h := (neg_le_abs (fderiv ℝ (logDensity f) v (basis i) *
    Clipped.projection i (v-x))).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (Continuation.Critical.Moderate.basis_bound f v i)
        (abs_nonneg _)))
  have he := (mul_le_mul_of_nonneg_right h (inverse_pos hr P (v-x)).le).trans
    (weighted_probe hr hu _ _ _)
  rw [bill,Clipped.flux_eq hf (probe_deriv hr i P x v).differentiableAt,
    probe,current,weighted,FisherAt]
  linarith only [mul_le_mul_of_nonneg_left he (hf.density.pos v).le]

theorem localized (hf : LogSlice f c C a A L) (hr : 0 < r) (hp : 1 < P)
    (hu : 2*P < 3) (x v : Velocity) :
    (closedBall x r).indicator f v ≤ 2^P/(3*slack P) * r^(2*P) *
      ∑ i : Fin 3, bill f P r x i v := by
  have hs := slack_pos hu
  have hf' := hf.density.pos v
  have hv := inverse_pos hr P (v-x)
  have h : 3*slack P * (f v * inverse P r (v-x)) ≤ ∑ i : Fin 3, bill f P r x i v := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => bill_bound hf hr hu x i v)
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num
    unfold slack
    linarith only [mul_le_mul_of_nonneg_left (divergence_bound hr hp x v) hf'.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  by_cases he : v ∈ closedBall x r
  · rw [indicator_of_mem he]
    refine le_trans (le_mul_of_one_le_right hf'.le (inverse_ball hr hp x he)) ?_
    exact le_of_eq (by field_simp)
  rw [indicator_of_notMem he]
  positivity

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
