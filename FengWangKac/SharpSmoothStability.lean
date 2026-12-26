import FengWangKac.SharpSmoothAverage
import FengWangKac.SharpSmoothDuality
import FengWangKac.SharpSmoothMixed

/-!
# Stability of the first marginal by symmetry and duality

The sole test input is the scalar specialization of the random
denominator estimate. Its factor 1/N offsets the N from the full
likelihood ratio. Only bounded measurable tests are required.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {F P G : Configuration N → ℝ} {ρ : Velocity → ℝ}
  {u : Configuration N → ℝ} {A B h p : ℝ}

def FirstTestEstimate (hn : 1 ≤ N) (P : Configuration N → ℝ) (ρ : Velocity → ℝ) (p B : ℝ) : Prop :=
  ∀ b : Configuration 1 → ℝ, Measurable b → (∀ x, ‖b x‖ ≤ 1) →
    Integrable (fun V => powerDensity P (tensorDensity ρ) (2-p) V * centeredTest ρ b V^2) ∧
    (∫ V, powerDensity P (tensorDensity ρ) (2-p) V * centeredTest ρ b V^2) ≤
      B / N * ∫ x, b x ^ 2 * (marginalDensity hn P x + tensorDensity ρ x)

theorem weighted_pair_test (hf : Integrable F) (hp : Integrable P)
    (hy : ∀ᵐ V ∂volume, 0 < P V) (hz : ∀ᵐ V ∂volume, 0 < G V)
    (hu : Measurable u)
    (hi : Integrable (fun V => powerDensity P G p V * (F V / P V - 1)^2))
    (hj : Integrable (fun V => powerDensity P G (2-p) V * u V ^ 2)) :
    (∫ V, u V * (F V - P V))^2 ≤
      (∫ V, powerDensity P G p V * (F V / P V - 1)^2) *
      (∫ V, powerDensity P G (2-p) V * u V ^ 2) := by
  refine (integral_cauchy_of_measurable hi (hu.aemeasurable.mul
    (hf.aemeasurable.sub hp.aemeasurable)) hj ?_).2
  filter_upwards [hy,hz] with V hv hw
  have hn (p : ℝ) := mul_nonneg hw.le (Real.rpow_nonneg (div_pos hv hw).le p)
  refine ⟨mul_nonneg (hn p) (sq_nonneg _),mul_nonneg (hn _) (sq_nonneg _),?_⟩
  have he : powerDensity P G p V * powerDensity P G (2-p) V = P V ^ 2 := by
    unfold powerDensity
    rw [mul_mul_mul_comm,← Real.rpow_add (div_pos hv hw),show p+(2-p) = 2 by ring,
      Real.rpow_two,div_pow,← sq,mul_div_cancel₀ _ (pow_pos hw 2).ne']
  rw [mul_mul_mul_comm,he]
  exact le_of_eq (by field_simp)

theorem stability_dual (hn : 1 ≤ N) (hF : EntropyPair F (tensorDensity ρ))
    (hP : EntropyPair P (tensorDensity ρ)) (he : ExchangeableDensity F)
    (he' : ExchangeableDensity P) (hg : PositiveDensity ρ)
    (hy : ∀ᵐ V ∂volume, 0 < P V) (hA : 0 ≤ A)
    (hi : Integrable (fun V => powerDensity P (tensorDensity ρ) p V * (F V / P V - 1)^2))
    (hw : (∫ V, powerDensity P (tensorDensity ρ) p V * (F V / P V - 1)^2) ≤ A * N * h^4)
    (ht : FirstTestEstimate hn P ρ p B) :
    TestBound volume (fun x => marginalDensity hn F x - marginalDensity hn P x)
      (fun x => marginalDensity hn P x + tensorDensity ρ x) (A * B * h^4) := by
  intro b hm hb
  obtain ⟨hj,hb'⟩ := ht b hm hb
  rw [← centered_test_pair hn hF hP he he' hg hm hb]
  have hz := ae_of_all (volume : Measure (Configuration N)) (tensorDensity_pos hg.pos)
  have hx := weighted_pair_test hF.integrable_left hP.integrable_left hy hz
    (centeredTest_measurable hm ρ) hi hj
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  refine (hx.trans (mul_le_mul hw hb' ?_ (by positivity))).trans_eq ?_
  · apply integral_nonneg_of_ae
    filter_upwards [hy,hz] with V hv hv'
    exact mul_nonneg (mul_nonneg hv'.le (Real.rpow_nonneg (div_pos hv hv').le _)) (sq_nonneg _)
  field_simp

theorem stability (hn : 1 ≤ N) (hF : EntropyPair F (tensorDensity ρ))
    (hP : EntropyPair P (tensorDensity ρ)) (he : ExchangeableDensity F)
    (he' : ExchangeableDensity P) (hg : PositiveDensity ρ)
    (hy : ∀ᵐ V ∂volume, 0 < P V) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hi : Integrable (fun V => powerDensity P (tensorDensity ρ) p V * (F V / P V - 1)^2))
    (hw : (∫ V, powerDensity P (tensorDensity ρ) p V * (F V / P V - 1)^2) ≤ A * N * h^4)
    (ht : FirstTestEstimate hn P ρ p B) :
    let D := fun x => marginalDensity hn F x - marginalDensity hn P x
    let S := fun x => marginalDensity hn P x + tensorDensity ρ x
    Integrable (fun x => D x ^ 2 / S x) ∧
      (∫ x, D x ^ 2 / S x) ≤ A * B * h^4 := by
  have hf := hF.marginal hg hn
  have hp := hP.marginal hg hn
  refine (stability_dual hn hF hP he he' hg hy hA hi hw ht).dual (by positivity)
    (hf.integrable_left.sub hp.integrable_left)
    (hp.integrable_left.aemeasurable.add (tensorDensity_integrable hg.integrable).aemeasurable) ?_
  filter_upwards [hp.nonneg] with x hx
  exact add_pos_of_nonneg_of_pos hx (tensorDensity_pos hg.pos x)

end FengWangKac.Sharp
