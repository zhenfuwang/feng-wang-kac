import FengWangKac.SharpSmoothEntropyTail
import FengWangKac.SharpTailBasic
import FengWangKac.Superadditivity

/-!
# Entropy transfer on a common reference

After multiplying by the reference density, the scalar weighted square
reduces to the same denominator as in the stability estimate. The linear
terms in the entropy remainders integrate to zero.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {k : ℕ} {F P G : Configuration k → ℝ} {r n : ℝ}

def remainderDensity (F G : Configuration k → ℝ) (x : Configuration k) :=
  G x * entropyRemainder (F x / G x)

theorem integrate_remainder (h : EntropyPair F G) :
    Integrable (remainderDensity F G) ∧
    (∫ x, remainderDensity F G x) = totalEntropy F G := by
  have he : remainderDensity F G =ᵐ[volume] (entropyDensity F G - F) + G := by
    filter_upwards [h.pos] with x hx
    simp only [remainderDensity,entropyRemainder,entropyDensity,Pi.add_apply,Pi.sub_apply]
    field_simp
  have hi := h.integrable.sub h.integrable_left
  refine ⟨(hi.add h.integrable_right).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add' hi h.integrable_right,
    integral_sub' h.integrable h.integrable_left,h.mass,h.reference_mass,sub_add_cancel]
  rfl

private theorem square_reference {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    c * ((a/c-b/c)^2 / (1+b/c)) = (a-b)^2 / (b+c) := by
  field_simp
  ring

theorem entropy_transfer_common (hF : EntropyPair F G) (hP : EntropyPair P G)
    (hn : 1 ≤ n) (hr : 1 < r) (hq : Integrable (powerDensity F G r))
    (hs : Integrable (fun x => (F x - P x)^2 / (P x + G x))) :
    totalEntropy F G ≤ 50 * totalEntropy P G +
      6 * (1+cutoffSlope r*log n) * (∫ x, (F x-P x)^2/(P x+G x)) +
      (2/(r-1)/n^3)*(∫ x, powerDensity F G r x) := by
  obtain ⟨hf,he⟩ := integrate_remainder hF
  obtain ⟨hp,he'⟩ := integrate_remainder hP
  let A := 6 * (1+cutoffSlope r*log n)
  let B := 2/(r-1)/n^3
  have h₁ := (hp.const_mul 50).add'' (hs.const_mul A)
  have h₂ := h₁.add'' (hq.const_mul B)
  rw [← he,← he']
  refine (integral_mono_ae hf h₂ ?_).trans_eq ?_
  · filter_upwards [hF.nonneg,hP.nonneg,hF.pos] with x ha hb hc
    have ht := mul_le_mul_of_nonneg_left
      (entropy_transfer_scalar (div_nonneg ha hc.le) (div_nonneg hb hc.le) hn hr) hc.le
    rw [mul_add,mul_add,mul_left_comm (G x) 50,
      mul_left_comm (G x) (6 * _),square_reference hb hc,mul_left_comm (G x) (2 / _ / _)] at ht
    exact ht
  · rw [integral_add h₁ (hq.const_mul B),integral_add (hp.const_mul 50) (hs.const_mul A),
      integral_const_mul,integral_const_mul,integral_const_mul]

end FengWangKac.Sharp
