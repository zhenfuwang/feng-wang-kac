import FengWangKac.BoltzmannHSLhKernel

/-! # The pointwise divergence estimate with a regularized Hardy weight -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Clipped
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

open Appendix.ClassicalUpgrade Higher
variable {i j : Fin 3} {ξ η₀ : Velocity} {Λ α η₁ κ n₀ : ℝ}
variable {u : ℝ → Velocity → ℝ}
variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : ℝ} {b : Angular} {W : Pair → ℝ} {S : Shell}


open Continuation.Morrey

def slack (p : ℝ) := (3-2*p)/6

theorem slack_pos (hu : 2*p < 3) : 0 < slack p := by unfold slack; linarith

theorem absorb (hp : 1 < p) (hu : 2*p < 3) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ha : 0 < a) (he : t^2 ≤ a) :
    s*t * a^(-p) ≤ slack p * a^(-p) + (slack p)^(1-2*p) * s^(2*p) := by
  have hd := slack_pos hu
  by_cases h : s*t ≤ slack p
  · exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  have hx : 0 < s*t := hd.trans (lt_of_not_ge h)
  have hh : s*t ≤ (slack p)^(1-2*p) * (s*t)^(2*p) := by
    have h₁ := Real.rpow_le_rpow_of_nonpos hd (le_of_not_ge h)
      (by linarith : 1-2*p ≤ 0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (s*t)^(2*p)))
    rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  have h₂ : t^(2*p) * a^(-p) ≤ 1 := by
    rw [Real.rpow_neg ha.le,← div_eq_mul_inv,div_le_one (by positivity),
      show t^(2*p) = (t^2)^p by rw [← Real.rpow_natCast_mul ht]; norm_num]
    exact Real.rpow_le_rpow (sq_nonneg _) he (by linarith)
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [Real.mul_rpow hs ht,mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h₂) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

theorem divergence_bound (hr : 0 < r) (hp : 1 < p) (x v : Velocity) :
    (3-2*p) * inverse p r (v-x) ≤
      ∑ i : Fin 3, fderiv ℝ (probe i p r x) v (basis i) := by
  have hR := radius_pos hr (v-x)
  have hi := inverse_pos hr p (v-x)
  have he (i : Fin 3) : fderiv ℝ (probe i p r x) v (basis i) =
      inverse p r (v-x) - 2*p*inverse p r (v-x) *
        (projection i (v-x)^2 / radius r (v-x)) := by
    rw [(probe_deriv hr i p x v).fderiv,current_formula hr,
      projection_self,projection_eq,mul_one,sq]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,projection_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  have h : ‖v-x‖^2 / radius r (v-x) ≤ 1 :=
    (div_le_one hR).mpr (le_add_of_nonneg_left (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*p*inverse p r (v-x))]

def expense (f : Velocity → ℝ) (p r : ℝ) (x : Velocity) (i : Fin 3) (v : Velocity) :=
  flux f (probe i p r x) (basis i) v + (slack p)^(1-2*p) * scorePrice f p i v

theorem probe_lower (hf : LogSlice f c C a A L) (hr : 0 < r) (hp : 1 < p)
    (hu : 2*p < 3) (x : Velocity) (i : Fin 3) (v : Velocity) :
    f v * (fderiv ℝ (probe i p r x) v (basis i) - slack p * inverse p r (v-x)) ≤
      expense f p r x i v := by
  have hi : |axis f i v * projection i (v-x)| * inverse p r (v-x) ≤
      slack p * inverse p r (v-x) + (slack p)^(1-2*p) * |axis f i v|^(2*p) := by
    rw [abs_mul]
    apply absorb hp hu (abs_nonneg _) (abs_nonneg _) (radius_pos hr _)
    rw [sq_abs]
    exact projection_sq _ _ _
  have he := mul_le_mul_of_nonneg_right (neg_le_abs (axis f i v * projection i (v-x)))
    (inverse_pos hr p (v-x)).le
  rw [expense,flux_eq hf (probe_deriv hr i p x v).differentiableAt,scorePrice,
    probe,current,← axis]
  linarith only [mul_le_mul_of_nonneg_left (he.trans hi) (hf.density.pos v).le]

theorem inverse_ball (hr : 0 < r) (hp : 1 < p) (x : Velocity)
    (hv : v ∈ closedBall x r) : 1 ≤ 2^p * r^(2*p) * inverse p r (v-x) := by
  have h : radius r (v-x) ≤ 2*r^2 := by
    rw [radius,two_mul]
    refine add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
    rwa [mem_closedBall,dist_eq_norm] at hv
  have hh : r^(2*p) = (r^2)^p := by rw [← Real.rpow_natCast_mul hr.le]; norm_num
  rw [hh,← Real.mul_rpow (by norm_num) (sq_nonneg _),inverse,Real.rpow_neg (radius_pos hr _).le,
    ← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos (radius_pos hr _) _)]
  exact Real.rpow_le_rpow (radius_pos hr _).le h (by linarith)

theorem hardy_local (hf : LogSlice f c C a A L) (hr : 0 < r) (hp : 1 < p)
    (hu : 2*p < 3) (x v : Velocity) :
    localPart x r f v ≤ 2^p/(3*slack p) * r^(2*p) *
      ∑ i : Fin 3, expense f p r x i v := by
  have hs := slack_pos hu
  have hf' := hf.density.pos v
  have hv := inverse_pos hr p (v-x)
  have h : 3*slack p * (f v * inverse p r (v-x)) ≤ ∑ i : Fin 3, expense f p r x i v := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => probe_lower hf hr hp hu x i v)
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num
    unfold slack
    linarith only [mul_le_mul_of_nonneg_left (divergence_bound hr hp x v) hf'.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  by_cases he : v ∈ closedBall x r
  · rw [localPart,indicator_of_mem he]
    refine le_trans (le_mul_of_one_le_right hf'.le (inverse_ball hr hp x he)) ?_
    exact le_of_eq (by field_simp)
  rw [localPart,indicator_of_notMem he]
  positivity

end Fisher.Clipped
end FengWangKac.Boltzmann
