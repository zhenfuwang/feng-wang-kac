import FengWangKac.WeightedCovarianceTube

/-!
# Uniform covariance bounds from mass, energy and a supremum bound

The energy bound controls the complement of a fixed ball. Inside that
ball a bounded density has uniformly small mass near the kernel of any
normalized linear operator. We obtain coercivity both for general linear
operators and for the vector product.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace

namespace FengWangKac

namespace WeightedCovariance

variable {f : Velocity → ℝ}

theorem integrable_operator (hc : Continuous f) (hn : ∀ v, 0 ≤ f v)
    (he : (∫ v, ‖v‖ ^ 2 * f v) = 3) (T : Operator) :
    Integrable (fun v => ‖T v‖ ^ 2 * f v) := by
  have hi : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    Integrable.of_integral_ne_zero (he.trans_ne (by norm_num))
  refine (hi.const_mul (‖T‖ ^ 2)).mono'
    ((T.continuous.norm.pow 2).mul hc).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn v)),← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) _) (hn v)

def envelope (K : ℝ) :=
  (closedBall (0 : Velocity) 4).indicator (fun _ => |K|)

theorem envelope_nonneg (K : ℝ) (v : Velocity) : 0 ≤ envelope K v :=
  indicator_nonneg (fun _ _ => abs_nonneg _) _

theorem envelope_integrable (K : ℝ) : Integrable (envelope K) :=
  (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
    measurableSet_closedBall

private theorem pointwise {K : ℝ} (hn : ∀ v, 0 ≤ f v) (hb : ∀ v, f v ≤ K)
    (n : ℕ) (T : Operator) (v : Velocity) :
    f v ≤ tube (envelope K) n T v + (1/16) * (‖v‖ ^ 2 * f v) +
      n * (‖T v‖ ^ 2 * f v) := by
  have hp := hn v
  by_cases hv : v ∈ closedBall (0 : Velocity) 4
  · have hu : f v ≤ envelope K v := by
      rw [envelope,indicator_of_mem hv]
      exact (hb v).trans (le_abs_self K)
    have he : (1 - n * ‖T v‖ ^ 2) * f v ≤ tube (envelope K) n T v :=
      mul_le_mul (le_max_left _ _) hu hp (le_max_right _ _)
    linarith only [he,mul_nonneg (sq_nonneg ‖v‖) hp]
  · rw [mem_closedBall,dist_zero_right,not_le] at hv
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hv.le 2) hp
    have h₂ : 0 ≤ tube (envelope K) n T v :=
      mul_nonneg (le_max_right _ _) (envelope_nonneg _ _)
    linarith only [h₁,h₂,show 0 ≤ n * (‖T v‖ ^ 2 * f v) by positivity]

theorem unit_bound {K : ℝ} (hc : Continuous f) (hn : ∀ v, 0 ≤ f v)
    (hm : (∫ v, f v) = 1) (he : (∫ v, ‖v‖ ^ 2 * f v) = 3) (hb : ∀ v, f v ≤ K)
    {n : ℕ} (hpos : 0 < n) (T : Operator)
    (ht : (∫ v, tube (envelope K) n T v) < 1/2) :
    1 / (4 * (n:ℝ)) ≤ ∫ v, ‖T v‖ ^ 2 * f v := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hj : Integrable (fun v => ‖v‖ ^ 2 * f v) :=
    Integrable.of_integral_ne_zero (he.trans_ne (by norm_num))
  have hg := envelope_integrable K
  have ht' := hg.mono' (tube_meas hg n T) (ae_of_all _ (tube_bound (envelope_nonneg K) n T))
  have h₁ := hj.const_mul (1/16)
  have h₂ := (integrable_operator hc hn he T).const_mul (n:ℝ)
  have h₃ := ht'.add'' h₁
  have h := integral_mono hi (h₃.add'' h₂) (pointwise hn hb n T)
  rw [hm,integral_add h₃ h₂,integral_add ht' h₁,integral_const_mul,integral_const_mul,he] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,ht]

theorem cross_operator_bound (x : Velocity) :
    ‖x‖ ^ 2 ≤ 2 * ‖(cross.flip x).toContinuousLinearMap‖ ^ 2 := by
  let T := (cross.flip x).toContinuousLinearMap
  have h (i : Fin 3) : ‖x‖ ^ 2 - x i ^ 2 ≤ ‖T‖ ^ 2 := by
    let e := EuclideanSpace.single i (1:ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hb := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm e) 2
    change ‖cross e x‖ ^ 2 ≤ _ at hb
    rw [cross_norm_sq,he] at hb
    simpa only [e,EuclideanSpace.inner_single_left,map_one,one_mul,one_pow,mul_one] using hb
  have hv : (∑ i, x i ^ 2) = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,hv] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  change _ ≤ 2 * ‖T‖ ^ 2
  linarith only [hs,sq_nonneg ‖T‖]

end WeightedCovariance

open WeightedCovariance

theorem weighted_covariance_lower (K : ℝ) :
    ∃ c > (0:ℝ), ∀ f : Velocity → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
      (∫ v, f v) = 1 → (∫ v, ‖v‖ ^ 2 * f v) = 3 → (∀ v, f v ≤ K) →
      ∀ T : Velocity →L[ℝ] Velocity, c * ‖T‖ ^ 2 ≤ ∫ v, ‖T v‖ ^ 2 * f v := by
  obtain ⟨n,hn,ht⟩ := tube_small (envelope_integrable K) (envelope_nonneg K)
  refine ⟨1 / (4 * (n:ℝ)),by positivity,?_⟩
  intro f hc hp hm he hb T
  by_cases hz : T = 0
  · simp [hz]
  let Y : Operator := ‖T‖⁻¹ • T
  have hY := ht Y (norm_smul_inv_norm (𝕜 := ℝ) hz)
  have h := unit_bound hc hp hm he hb hn Y hY
  have heq : (fun v => ‖T v‖ ^ 2 * f v) = fun v => ‖T‖ ^ 2 * (‖Y v‖ ^ 2 * f v) := by
    funext v
    have hT : ‖T‖ • Y = T := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
    conv_lhs => rw [← hT]
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow,mul_assoc]
  rw [heq,integral_const_mul,mul_comm (1 / _)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem weighted_cross_lower (K : ℝ) :
    ∃ c > (0:ℝ), ∀ f : Velocity → ℝ, Continuous f → (∀ v, 0 ≤ f v) →
      (∫ v, f v) = 1 → (∫ v, ‖v‖ ^ 2 * f v) = 3 → (∀ v, f v ≤ K) →
      ∀ x : Velocity, c * ‖x‖ ^ 2 ≤ ∫ v, ‖cross v x‖ ^ 2 * f v := by
  obtain ⟨c,hc,h⟩ := weighted_covariance_lower K
  refine ⟨c/2,by positivity,?_⟩
  intro f hf hp hm he hb x
  refine le_trans ?_ (h f hf hp hm he hb (cross.flip x).toContinuousLinearMap)
  linarith only [mul_le_mul_of_nonneg_left (cross_operator_bound x) hc.le]

end FengWangKac
