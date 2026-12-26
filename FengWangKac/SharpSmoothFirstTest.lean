import FengWangKac.SharpSmoothGhostLabels
import FengWangKac.SharpSmoothGhostScalar
import FengWangKac.SharpSmoothStability
import FengWangKac.SharpLabelsRatio

/-!
# The empirical test estimate for stability

The factor of N in each sum of second moments is offset by the two
powers of N in the normalized empirical average. No upper bound on the
likelihood is needed.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal Ghost

theorem first_test {p : ℝ} (hp : 1 < p) (hp' : p ≤ 2) :
    ∃ B > (0:ℝ), ∀ {n : ℕ} {P : Configuration n → ℝ} {f : Velocity → ℝ}
      (hn : 1 ≤ n), EntropyPair P (tensorDensity f) → ExchangeableDensity P →
      PositiveDensity f → FirstTestEstimate hn P f p B := by
  obtain ⟨r,hr,har⟩ := choose_order (show 2-p < 1 by linarith)
  refine ⟨scalarConstant r,scalarConstant_pos r,?_⟩
  intro n P f hn hP he hf b hm hb
  let μ := law (hf.law : Measure Velocity) n
  let R := labelRatio P f
  let Z := fun X => value (copies n b) X - ∫ Y, value (copies n b) Y ∂μ
  obtain ⟨hR,hi,h₀,_⟩ := ratio_properties hP hf
  obtain ⟨hj,hj'⟩ := scalar_estimate (copies_test hm hb) hR hi h₀
    (sub_nonneg.mpr hp') hr har
  have hw : μ = weighted volume (tensorDensity f) := (hf.tensor_law n).symm
  have ig : Integrable (tensorDensity (N := n) f) := tensorDensity_integrable hf.integrable
  have hg : 0 ≤ᵐ[volume] (tensorDensity (N := n) f) :=
    ae_of_all _ fun X => (tensorDensity_pos hf.pos X).le
  have h₁ : Integrable (fun X => (n:ℝ)⁻¹ ^ 2 * (R X ^ (2-p) * Z X ^ 2)) μ :=
    hj.const_mul _
  have eq : (fun X => powerDensity P (tensorDensity f) (2-p) X * centeredTest f b X ^ 2) =
      (fun X => tensorDensity f X * ((n:ℝ)⁻¹ ^ 2 * (R X ^ (2-p) * Z X ^ 2))) := by
    funext X
    rw [centered_eq hf hm hb]
    change tensorDensity f X * (R X ^ (2-p)) * ((n:ℝ)⁻¹ * Z X)^2 = _
    ring
  rw [eq]
  rw [hw,integrable_weighted ig hg] at h₁
  refine ⟨h₁,?_⟩
  rw [← integral_weighted ig hg,← hw,integral_const_mul]
  let u := copies n b
  have h₂ : (∫ X, R X * Ghost.weight u X ∂μ) =
      n * ∫ x, b x ^ 2 * marginalDensity hn P x :=
    (ratio_integral hf (Ghost.weight u)).trans (weight_marginal hn hP he hf hm hb)
  have h₃ := weight_integral hf hm hb n
  have hm' := hP.marginal hf hn
  have h₄ := hm'.integrable_left.bdd_mul (hm.pow_const 2).aestronglyMeasurable
    ⟨1,square_test hb⟩
  have h₅ := hm'.integrable_right.bdd_mul (hm.pow_const 2).aestronglyMeasurable
    ⟨1,square_test hb⟩
  refine (mul_le_mul_of_nonneg_left hj' (sq_nonneg _)).trans_eq ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  change (n:ℝ)⁻¹ ^ 2 * (scalarConstant r *
    ((∫ X, R X * Ghost.weight u X ∂μ) + (∫ X, Ghost.weight (copies n b) X ∂law (hf.law : Measure Velocity) n))) = _
  rw [h₂,h₃]
  simp_rw [mul_add (_ ^ 2) (marginalDensity hn P _) (tensorDensity f _)]
  rw [integral_add h₄ h₅]
  field_simp

end FengWangKac.Sharp
