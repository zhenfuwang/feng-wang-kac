import FengWangKac.SharpSmoothProductLaw
import FengWangKac.SharpSmoothGhostPair
import FengWangKac.SharpSmoothAverage
import FengWangKac.SharpRosenthalTest

/-!
# Centering and evaluating one-label tests

The first moment is computed under the independent reference law.
Exchangeability identifies the weighted second moments with the first
marginal of the interacting law.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {n : ℕ} {P : Configuration n → ℝ} {f : Velocity → ℝ}
  {b : Configuration 1 → ℝ}

def copies (n : ℕ) (b : Configuration 1 → ℝ) (_ : Fin n) (v : Velocity) :=
  b (fun _ => v)

theorem copies_test (hm : Measurable b) (hb : ∀ x, ‖b x‖ ≤ 1) (i : Fin n) :
    Test (copies n b i) :=
  ⟨hm.comp (measurable_pi_lambda _ fun _ => measurable_id),1,
    fun v => by simpa only [Real.norm_eq_abs] using hb (fun _ => v)⟩

theorem value_integral (hf : PositiveDensity f) (hm : Measurable b)
    (hb : ∀ x, ‖b x‖ ≤ 1) (n : ℕ) :
    (∫ X, value (copies n b) X ∂law (hf.law : Measure Velocity) n) =
      n * ∫ x : Configuration 1, b x * tensorDensity f x := by
  let μ := (hf.law : Measure Velocity)
  have hu (i : Fin n) := measurePreserving_eval (fun _ : Fin n => μ) i
  have hv (i : Fin n) :
      (∫ X, copies n b i (X i) ∂law μ n) = ∫ x : Configuration 1, b x * tensorDensity f x := by
    have he := integral_map (μ := Measure.pi (fun _ : Fin n => μ)) (hu i).measurable.aemeasurable
      (copies_test hm hb i).meas.aestronglyMeasurable
    rw [(hu i).map_eq] at he
    exact he.symm.trans (hf.integral_one b)
  unfold value
  rw [integral_finset_sum _ fun i _ =>
    ((copies_test hm hb i).comp (measurable_pi_apply i)).integ _]
  change (∑ i, ∫ X, copies n b i (X i) ∂law μ n) = _
  simp only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem centered_eq (hf : PositiveDensity f) (hm : Measurable b)
    (hb : ∀ x, ‖b x‖ ≤ 1) (n : ℕ) (X : Configuration n) :
    centeredTest f b X = (n:ℝ)⁻¹ * (value (copies n b) X -
      ∫ Y, value (copies n b) Y ∂law (hf.law : Measure Velocity) n) := by
  rw [value_integral hf hm hb]
  simp only [centeredTest,value,copies,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem square_test (hb : ∀ x, ‖b x‖ ≤ 1) (x : Configuration 1) : ‖b x ^ 2‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hb x)

theorem weight_integral (hf : PositiveDensity f) (hm : Measurable b)
    (hb : ∀ x, ‖b x‖ ≤ 1) (n : ℕ) :
    (∫ X, weight (copies n b) X ∂law (hf.law : Measure Velocity) n) =
      n * ∫ x : Configuration 1, b x ^ 2 * tensorDensity f x := by
  simpa only [weight,copies,Real.norm_eq_abs,sq_abs,value] using
    value_integral hf (hm.pow_const 2) (square_test hb) n

theorem weight_marginal (hn : 1 ≤ n) (hP : EntropyPair P (tensorDensity f))
    (he : ExchangeableDensity P) (hf : PositiveDensity f) (hm : Measurable b)
    (hb : ∀ x, ‖b x‖ ≤ 1) :
    (∫ X, P X * weight (copies n b) X) =
      n * ∫ x : Configuration 1, b x ^ 2 * marginalDensity hn P x := by
  let φ (i : Fin n) (X : Configuration n) := b (fun _ => X i) ^ 2
  have hi (i : Fin n) : Integrable (fun X => φ i X * P X) :=
    hP.integrable_left.bdd_mul ((hm.pow_const 2).comp
      (measurable_pi_lambda _ fun _ => measurable_pi_apply i)).aestronglyMeasurable
      ⟨1,fun X => square_test hb (fun _ => X i)⟩
  have hw (i : Fin n) : (∫ X, φ i X * P X) = ∫ x, b x ^ 2 * marginalDensity hn P x :=
    he.all_marginals hP hf hn ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
      _ (hm.pow_const 2) (square_test hb)
  simp only [weight,Real.norm_eq_abs,sq_abs,mul_comm (P _),sum_mul]
  change (∫ X, ∑ i, φ i X * P X) = _
  rw [integral_finset_sum _ fun i _ => hi i]
  simp only [hw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end FengWangKac.Sharp.Ghost
