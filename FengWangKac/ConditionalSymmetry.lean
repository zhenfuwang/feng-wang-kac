import FengWangKac.ConditionalEntropy

/-! # Conditioning an exchangeable law on one particle -/

noncomputable section
open MeasureTheory

namespace FengWangKac.ExchangeableDensity

open JointEntropyPair

variable {n k r N : ℕ} {F : Configuration N → ℝ}

/-- The integral over the discarded labels is independent of their enumeration. -/
theorem left_eq (h : ExchangeableDensity F) (e d : Fin k ⊕ Fin r ≃ Fin N) :
    leftMarginal (F ∘ joinBlocks e) =ᵐ[volume] leftMarginal (F ∘ joinBlocks d) := by
  have he : ∀ᵐ z ∂volume, F (joinBlocks e z) = F (joinBlocks d z) := by
    filter_upwards [(measurePreserving_joinBlocks d).quasiMeasurePreserving.ae
      (h (e.symm.trans d))] with z hz
    refine Eq.trans ?_ hz
    congr 1
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [Function.comp_apply,Equiv.trans_apply,e.symm_apply_apply,joinBlocks_apply]
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact integral_congr_ae hx

/-- Permutations of the remaining labels still preserve the conditional law. -/
theorem conditional_exchangeable (h : ExchangeableDensity F) (e : Fin k ⊕ Fin n ≃ Fin N) :
    ∀ᵐ x ∂volume, ExchangeableDensity (conditional (F ∘ joinBlocks e) x) := by
  unfold ExchangeableDensity
  apply ae_all_iff.mpr
  intro σ
  let τ := e.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans e)
  have he : ∀ᵐ z : Configuration k × Configuration n ∂volume,
      F (joinBlocks e (z.1,z.2 ∘ σ)) = F (joinBlocks e z) := by
    filter_upwards [(measurePreserving_joinBlocks e).quasiMeasurePreserving.ae
      (h τ)] with z hz
    refine Eq.trans ?_ hz
    congr 1
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j <;> simp [τ,joinBlocks_apply]
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  filter_upwards [hx] with y hy
  exact congrArg (fun b => b / leftMarginal (F ∘ joinBlocks e) x) hy

def lead (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm _ _))

def extend (e : Fin k ⊕ Fin r ≃ Fin n) : Fin (k+1) ⊕ Fin r ≃ Fin (n+1) :=
  (Equiv.sumCongr (lead k).symm (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) e).trans (lead n)))

theorem extend_apply (e : Fin k ⊕ Fin r ≃ Fin n)
    (x : Configuration 1) (y : Configuration k) (z : Configuration r) :
    joinBlocks (extend e) (joinBlocks (lead k) (x,y),z) =
      joinBlocks (lead n) (x,joinBlocks e (y,z)) := by
  funext i
  obtain ⟨j,rfl⟩ := (extend e).surjective i
  rw [joinBlocks_apply]
  rcases j with j | j
  · obtain ⟨a,rfl⟩ := (lead k).surjective j
    cases a <;> simp [extend,joinBlocks_apply]
  · simp [extend,joinBlocks_apply]

end FengWangKac.ExchangeableDensity
