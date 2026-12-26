import FengWangKac.ConditionalMarginal
import FengWangKac.ConditionalBlocks

/-!
# Comparison of conditional costs for nested particle blocks
-/

noncomputable section
open MeasureTheory

namespace FengWangKac.ExchangeableDensity

open JointEntropyPair

variable {n k r : ℕ} {F : Configuration (n+1) → ℝ} {f : Velocity → ℝ}

theorem compare_cost (h : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin k ⊕ Fin r ≃ Fin n)
    (ih : ∀ G : Configuration n → ℝ, ExchangeableDensity G → EntropyPair G (tensorDensity f) →
      n * totalEntropy (leftMarginal (G ∘ joinBlocks e)) (tensorDensity f) ≤
        k * totalEntropy G (tensorDensity f)) :
    let J := F ∘ joinBlocks (lead n)
    let M := leftMarginal (F ∘ joinBlocks (extend e))
    n * (totalEntropy M (tensorDensity f) - totalEntropy (leftMarginal J) (tensorDensity f)) ≤
    k * (totalEntropy F (tensorDensity f) - totalEntropy (leftMarginal J) (tensorDensity f)) := by
  intro J M
  let K := M ∘ joinBlocks (lead k)
  have hM : EntropyPair M (tensorDensity f) := (hF.split hf (extend e)).left_pair
  have hJ := hF.split hf (lead n)
  have hK := hM.split hf (lead k)
  have hnest := nested hF hf e
  have he : totalEntropy (leftMarginal K) (tensorDensity f) =
      totalEntropy (leftMarginal J) (tensorDensity f) := by
    apply integral_congr_ae
    filter_upwards [hnest] with x hx
    simp only [entropyDensity,show leftMarginal K x = leftMarginal J x from hx.1]
  have he' := split_cost hM hf
  rw [he] at he'
  rw [← he',← split_cost hF hf,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (hK.cost_integrable.const_mul _) (hJ.cost_integrable.const_mul _)
  filter_upwards [hK.chain_rule,hJ.chain_rule,hJ.left_pair.nonneg,hnest,
    h.conditional_exchangeable (lead n)] with x hk hn hx hm hsym
  rw [hk.2,hn.2,hm.1,hm.2,mul_left_comm (n:ℝ),mul_left_comm (k:ℝ)]
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (ih _ hsym (hn.1 hp)) hp.le

end FengWangKac.ExchangeableDensity
