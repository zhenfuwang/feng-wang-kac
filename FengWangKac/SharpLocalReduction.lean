import FengWangKac.SharpLocalCurvature
import FengWangKac.SharpLocalAverage
import FengWangKac.SharpPowerEntropy

/-!
# Reduction of the local entropy estimate to a two-label inequality

The full moment and the pair bound have the same exponent p. The resulting
constant is independent of the number of particles and the block size.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp

variable {N k : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ} {p C M : ℝ}

theorem blockD_lower (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hk : 0 < k) (hkn : k ≤ N) :
    k * blockD F f 1 ≤ blockD F f k := by
  have h₁ : 1 ≤ N := hk.trans_le hkn
  rw [blockD_eq h₁,blockD_eq hkn]
  refine common_marginal_entropy_bound hf (hF.marginal hf h₁).integrable_left
    (hF.marginal hf hkn) ?_ k (by simp)
  let d := Fin.castLEEmb hkn
  intro ι φ hm hb
  have ht : Measurable (fun V : Configuration k => φ (V ∘ ι)) :=
    hm.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (ι i))
  exact ((h.all_marginals hF hf hkn d) _ ht (fun V => hb (V ∘ ι))).symm.trans
    ((h.all_marginals hF hf h₁ (ι.trans d)) φ hm hb)

def localConstant (p C M : ℝ) := 8 * (M / (p-1)) + 2 * (C * (2 + M))

theorem local_of_pair (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hp : 1 < p) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : Integrable (powerDensity F (tensorDensity f) p))
    (hm : (∫ V, powerDensity F (tensorDensity f) p V) ≤ M) (hpair : PairBound f p C)
    (hk : 0 < k) (hkn : k ≤ N) :
    0 ≤ blockD F f k - k * blockD F f 1 ∧
    blockD F f k - k * blockD F f 1 ≤
      localConstant p C M * k * ((k:ℝ) - 1) / (N:ℝ)^2 := by
  have hn := hk.trans_le hkn
  have hb : totalEntropy F (tensorDensity f) ≤ M / (p - 1) :=
    entropy_of_power hF hp hi (hm.trans (by linarith [add_one_le_exp M]))
  refine ⟨sub_nonneg.mpr (blockD_lower h hF hf hk hkn),?_⟩
  apply local_entropy_of_curvature (D := blockD F f) (B := M/(p-1)) (C := C*(2+M))
    hn (blockD_zero hF hf) (blockD_nonneg hF hf hn) (div_nonneg hM (sub_nonneg.mpr hp.le))
    (by positivity) (fun i hi => (blockD_le_full h hF hf hi).trans hb) _ hk hkn
  intro j hj
  have hjn : j ≤ N := by omega
  let e : Fin j ⊕ Fin (N-j) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hjn))
  have h₂ := average_pair h hF hf e (by omega) hp hi hC hpair
  rw [Nat.cast_sub hjn] at h₂
  rw [mul_div_right_comm]
  exact h₂.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (by positivity))

end FengWangKac.Sharp
