import FengWangKac.SuperadditivityMarginals

/-!
# Conditional relative entropy for a product reference

The chain rule is first proved on each fiber of positive mass. Empty
fibers have zero contribution on both sides of the integrated identity.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.JointEntropyPair

variable {k n : ℕ} {J : Configuration k × Configuration n → ℝ}
  {A : Configuration k → ℝ} {B : Configuration n → ℝ}

def conditional (J : Configuration k × Configuration n → ℝ)
    (x : Configuration k) (y : Configuration n) := J (x,y) / leftMarginal J x

def cost (J : Configuration k × Configuration n → ℝ) (A : Configuration k → ℝ)
    (B : Configuration n → ℝ) (x : Configuration k) :=
  (∫ y, jointEntropyDensity J A B (x,y)) - entropyDensity (leftMarginal J) A x

theorem cost_integrable (h : JointEntropyPair J A B) : Integrable (cost J A B) :=
  h.integrable.integral_prod_left.sub h.left_pair.integrable

theorem integral_cost (h : JointEntropyPair J A B) :
    (∫ x, cost J A B x) = (∫ z, jointEntropyDensity J A B z) -
      totalEntropy (leftMarginal J) A := by
  unfold cost totalEntropy
  rw [integral_sub h.integrable.integral_prod_left h.left_pair.integrable,
    ← integral_prod _ h.integrable]
  rfl

theorem chain_rule (h : JointEntropyPair J A B) :
    ∀ᵐ x ∂volume, (0 < leftMarginal J x → EntropyPair (conditional J x) B) ∧
      cost J A B x = leftMarginal J x * totalEntropy (conditional J x) B := by
  have hnn : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, 0 ≤ J (x,y) := Measure.ae_ae_of_ae_prod h.nonneg
  filter_upwards [h.left_pair.nonneg,hnn,h.integrable_joint.prod_right_ae,
    h.integrable.prod_right_ae] with x hx hn hi he
  rcases hx.eq_or_lt with hz | hp
  · have hz' := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
    have hz'' : (fun y => jointEntropyDensity J A B (x,y)) =ᵐ[volume] 0 := by
      filter_upwards [hz'] with y hy
      simp [jointEntropyDensity,hy]
    simp [cost,integral_congr_ae hz'',entropyDensity,← hz]
  let c := log (leftMarginal J x / A x)
  have heq : entropyDensity (conditional J x) B =
      fun y => (jointEntropyDensity J A B (x,y) - J (x,y) * c) / leftMarginal J x := by
    funext y
    by_cases hy : J (x,y) = 0
    · simp [entropyDensity,conditional,jointEntropyDensity,hy]
    have ha := (h.left_pos x).ne'
    have hb := (h.right_pos y).ne'
    unfold entropyDensity conditional jointEntropyDensity c
    rw [log_div (div_ne_zero hy hp.ne') hb, log_div hy hp.ne',
      log_div hy (mul_ne_zero ha hb),log_mul ha hb,log_div hp.ne' ha]
    ring
  refine ⟨fun _ => ⟨?_,ae_of_all _ h.right_pos,?_,h.right_mass,?_⟩,?_⟩
  · exact hn.mono fun _ hy => div_nonneg hy hp.le
  · unfold conditional
    rw [integral_div]
    exact div_self hp.ne'
  · rw [heq]
    exact (he.sub (hi.mul_const c)).div_const _
  · unfold totalEntropy
    rw [heq, integral_div, mul_div_cancel₀ _ hp.ne', integral_sub he (hi.mul_const c),
      integral_mul_const]
    rfl

end FengWangKac.JointEntropyPair
