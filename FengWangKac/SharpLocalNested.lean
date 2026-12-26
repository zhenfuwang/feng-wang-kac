import FengWangKac.ConditionalMarginal
import FengWangKac.ConditionalBlocks

/-!
# Conditioning on a block of arbitrary size

Reveal j labels, retain k more and integrate the remaining r. Marginalizing
and conditioning in either order gives the same density almost everywhere.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac.Sharp
open JointEntropyPair ExchangeableDensity

variable {N j k m r : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}

def extendBlock (e : Fin j ⊕ Fin m ≃ Fin N) (d : Fin k ⊕ Fin r ≃ Fin m) :
    Fin (j+k) ⊕ Fin r ≃ Fin N :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) d).trans e))

theorem extendBlock_apply (e : Fin j ⊕ Fin m ≃ Fin N) (d : Fin k ⊕ Fin r ≃ Fin m)
    (x : Configuration j) (y : Configuration k) (z : Configuration r) :
    joinBlocks (extendBlock e d) (joinBlocks finSumFinEquiv (x,y),z) =
      joinBlocks e (x,joinBlocks d (y,z)) := by
  funext i
  obtain ⟨a,rfl⟩ := (extendBlock e d).surjective i
  rw [joinBlocks_apply]
  rcases a with a | a
  · obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective a
    simp only [Sum.elim_inl,joinBlocks_apply]
    cases b <;> simp [extendBlock,joinBlocks_apply]
  · simp [extendBlock,joinBlocks_apply]

theorem nested_block (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (e : Fin j ⊕ Fin m ≃ Fin N) (d : Fin k ⊕ Fin r ≃ Fin m) :
    let J := F ∘ joinBlocks e
    let M := leftMarginal (F ∘ joinBlocks (extendBlock e d))
    let K := M ∘ joinBlocks finSumFinEquiv
    ∀ᵐ x ∂volume, leftMarginal K x = leftMarginal J x ∧
      conditional K x = leftMarginal (conditional J x ∘ joinBlocks d) := by
  intro J M K
  have he (x : Configuration j) (y : Configuration k) :
      K (x,y) = ∫ z, J (x,joinBlocks d (y,z)) := by
    simp only [K,M,J,Function.comp_apply,leftMarginal,extendBlock_apply]
  filter_upwards [(hF.split hf e).integrable_joint.prod_right_ae] with x hx
  have ii := ((measurePreserving_joinBlocks d).integrable_comp_emb
    (joinBlocks d).measurableEmbedding).mpr hx
  have hx' : leftMarginal K x = leftMarginal J x := by
    refine Eq.trans ?_ ((measurePreserving_joinBlocks d).integral_comp' (fun y => J (x,y)))
    refine Eq.trans ?_ (integral_prod _ ii).symm
    exact integral_congr_ae (ae_of_all _ (he x))
  refine ⟨hx',?_⟩
  funext y
  rw [conditional,hx',he]
  exact (integral_div _ _).symm

end FengWangKac.Sharp
