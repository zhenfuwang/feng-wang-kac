import FengWangKac.ConditionalSymmetry

/-! # Marginalization commutes with conditioning on a retained label -/

noncomputable section
open MeasureTheory

namespace FengWangKac.ExchangeableDensity

open JointEntropyPair

variable {n k r : ℕ} {F : Configuration (n+1) → ℝ}
  {f : Velocity → ℝ}

/-- Fubini on the remaining labels gives the same first marginal in both laws. -/
theorem nested (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin k ⊕ Fin r ≃ Fin n) :
    let J := F ∘ joinBlocks (lead n)
    let M := leftMarginal (F ∘ joinBlocks (extend e))
    let K := M ∘ joinBlocks (lead k)
    ∀ᵐ x ∂volume, leftMarginal K x = leftMarginal J x ∧
      conditional K x = leftMarginal (conditional J x ∘ joinBlocks e) := by
  intro J M K
  have he (x : Configuration 1) (y : Configuration k) :
      K (x,y) = ∫ z, J (x,joinBlocks e (y,z)) := by
    simp only [K,M,J,Function.comp_apply,leftMarginal,extend_apply]
  filter_upwards [(hF.split hf (lead n)).integrable_joint.prod_right_ae] with x hx
  have ii := ((measurePreserving_joinBlocks e).integrable_comp_emb
    (joinBlocks e).measurableEmbedding).mpr hx
  have hx' : leftMarginal K x = leftMarginal J x := by
    refine Eq.trans ?_ ((measurePreserving_joinBlocks e).integral_comp' (fun y => J (x,y)))
    refine Eq.trans ?_ (integral_prod _ ii).symm
    exact integral_congr_ae (ae_of_all _ (he x))
  refine ⟨hx',?_⟩
  funext y
  rw [conditional,hx',he]
  exact (integral_div _ _).symm

theorem split_cost {m : ℕ} {G : Configuration (m+1) → ℝ}
    (hG : EntropyPair G (tensorDensity f)) (hf : PositiveDensity f) :
    (∫ x, cost (G ∘ joinBlocks (lead m)) (tensorDensity f) (tensorDensity f) x) =
      totalEntropy G (tensorDensity f) -
      totalEntropy (leftMarginal (G ∘ joinBlocks (lead m))) (tensorDensity f) := by
  rw [(hG.split hf (lead m)).integral_cost,jointEntropyDensity_joinBlocks]
  exact congrArg (fun z => z - totalEntropy (leftMarginal (G ∘ joinBlocks (lead m)))
    (tensorDensity f)) ((measurePreserving_joinBlocks (lead m)).integral_comp'
      (entropyDensity G (tensorDensity f)))

end FengWangKac.ExchangeableDensity
