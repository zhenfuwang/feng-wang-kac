import FengWangKac.SharpLocalBlock

/-!
# Exact entropy increments on conditioning fibers

The increment from j to j+k is the conditional k-label entropy averaged
against the j-label law. The formula includes fibers of zero mass.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp
open JointEntropyPair ExchangeableDensity

variable {N j k m : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}

theorem block_increment (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (e : Fin j ⊕ Fin m ≃ Fin N) (hk : k ≤ m) :
    let J := F ∘ joinBlocks e
    let g := fun x => leftMarginal J x * blockD (conditional J x) f k
    Integrable g ∧ (∫ x, g x) = blockD F f (j+k) - blockD F f j := by
  intro J g
  let d : Fin k ⊕ Fin (m-k) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let M := leftMarginal (F ∘ joinBlocks (extendBlock e d))
  let K := M ∘ joinBlocks (finSumFinEquiv (m := j) (n := k))
  have hM : EntropyPair M (tensorDensity f) := (hF.split hf (extendBlock e d)).left_pair
  have hK := hM.split hf (finSumFinEquiv (m := j) (n := k))
  have hn := nested_block hF hf e d
  have he : cost K (tensorDensity f) (tensorDensity f) =ᵐ[volume] g := by
    filter_upwards [hn,hK.chain_rule] with x hx hs
    rw [hs.2,hx.1,hx.2]
    simp only [g,blockD_eq hk]
    rfl
  have he' : totalEntropy (leftMarginal K) (tensorDensity f) =
      totalEntropy (leftMarginal J) (tensorDensity f) := by
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    simp only [entropyDensity,show leftMarginal K x = leftMarginal J x from hx.1]
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin] at hc
  have h₁ : j + k ≤ N := by omega
  have h₂ : j ≤ N := by omega
  refine ⟨hK.cost_integrable.congr he,?_⟩
  rw [← integral_congr_ae he,hK.integral_cost,he',jointEntropyDensity_joinBlocks,
    blockD_eq h₁,blockD_eq h₂,
    ← h.left_entropy (extendBlock e d) h₁,← h.left_entropy e h₂]
  exact congrArg (fun v => v - totalEntropy (leftMarginal J) (tensorDensity f))
    ((measurePreserving_joinBlocks (finSumFinEquiv (m := j) (n := k))).integral_comp'
      (entropyDensity M (tensorDensity f)))

end FengWangKac.Sharp
