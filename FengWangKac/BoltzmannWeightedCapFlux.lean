import FengWangKac.BoltzmannWeightedCapCutoff

/-! # A uniform annular error in the localized Hardy flux -/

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

open Clipped Higher
variable {i₀ : Fin 3}

theorem Cutoff.probe_bound (hg : Cutoff g x K) (hp : 1 < P) (hr : 0 < r)
    (i : Fin 3) (v : Velocity) :
    |probe i P r x v * fderiv ℝ g v (basis i)| ≤ K := by
  by_cases hv : dist v x < 1
  · rw [hg.zero_inner hv]
    simpa using hg.nonneg
  have he : 1 ≤ ‖v-x‖ := by rw [← dist_eq_norm]; exact le_of_not_gt hv
  have h : |probe i P r x v| ≤ 1 := by
    rw [probe,current,abs_mul,abs_of_pos (inverse_pos hr _ _)]
    refine (mul_le_mul_of_nonneg_right (projection_le _ _) (inverse_pos hr P (v-x)).le).trans ?_
    have hh : ‖v-x‖ ≤ Clipped.radius r (v-x) := by
      unfold Clipped.radius
      nlinarith [sq_nonneg r]
    rw [inverse,Real.rpow_neg (radius_pos hr _).le,← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos (radius_pos hr _) _)]
    exact hh.trans ((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (he.trans hh) hp.le))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) h).trans ?_
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ g v).le_opNorm _).trans (by rw [norm_basis,mul_one]; exact hg.slope v)

theorem Cutoff.flux_ineq (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hp : 1 < P) (hr : 0 < r) (i : Fin 3) (v : Velocity) :
    g v * Clipped.flux f (probe i P r x) (basis i) v ≤
      Clipped.flux f (g*probe i P r x) (basis i) v + K*(closedBall x 2).indicator f v := by
  have h := (probe_deriv hr i P x v).differentiableAt
  have hd := hg.regular v
  rw [Clipped.flux_eq hf h,Clipped.flux_eq hf (hd.mul h),fderiv_mul hd h]
  simp only [Pi.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  by_cases hv : v ∈ closedBall x 2
  · rw [indicator_of_mem hv]
    linarith only [mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (hg.probe_bound hp hr i v)) (hf.density.pos v).le]
  rw [indicator_of_notMem hv,hg.zero_outer hv]
  simp [hg.outer v hv]

def trim (x : Velocity) (g : Velocity → ℝ) :=
  (closedBall x 2).indicator g

theorem Cutoff.trim_le (hg : Cutoff g x K) (hf : ∀ v, 0 ≤ f v) (v : Velocity) :
    g v * f v ≤ trim x f v := by
  unfold trim
  by_cases hv : v ∈ closedBall x 2
  · rw [indicator_of_mem hv]; exact mul_le_of_le_one_left (hf _) (hg.range v).2
  rw [indicator_of_notMem hv,hg.outer v hv,zero_mul]

def localBill (f g : Velocity → ℝ) (x : Velocity) (K P r : ℝ) (i : Fin 3) (v : Velocity) :=
  Clipped.flux f (g*probe i P r x) (basis i) v +
    K*trim x f v + (slack P)⁻¹ * weighted (trim x (FisherAt f)) x (P-1) r v

theorem Cutoff.bill_le (hg : Cutoff g x K) (hf : LogSlice f c C a A L)
    (hp : 1 < P) (hu : 2*P < 3) (hr : 0 < r) (i : Fin 3) (v : Velocity) :
    g v * bill f P r x i v ≤ localBill f g x K P r i v := by
  rw [bill,mul_add,localBill]
  refine add_le_add (hg.flux_ineq hf hp hr i v) ?_
  rw [weighted,weighted,mul_left_comm (g v),← mul_assoc (g v)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hg.trim_le (fisherAt_pos hf.density) v)
      (inverse_pos hr _ _).le) (inv_nonneg.mpr (slack_pos hu).le)

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
