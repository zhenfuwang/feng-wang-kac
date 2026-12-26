import FengWangKac.SharpRosenthalProduct

/-!
# Product measure on two groups and the reserve group
-/

noncomputable section
open MeasureTheory
namespace FengWangKac.Sharp.Ghost
open Rosenthal

abbrev Layout (N n k : ℕ) := (Fin n ⊕ Fin n ⊕ Fin k) ≃ Fin N
abbrev Triple (α : Type*) (n k : ℕ) := (Fin n → α) × (Fin n → α) × (Fin k → α)

namespace Layout

variable {N n k : ℕ} {α : Type*} [MeasurableSpace α] (e : Layout N n k)

def first (i : Fin n) : Fin N := e (.inl i)
def second (i : Fin n) : Fin N := e (.inr (.inl i))
def last (i : Fin k) : Fin N := e (.inr (.inr i))

theorem disjoint (i j : Fin n) : first e i ≠ second e j :=
  e.injective.ne (by simp)

theorem second_inj : Function.Injective (second e) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))

def reserve : Fin k ↪ Fin N := ⟨last e,fun _ _ h =>
  Sum.inr.inj (Sum.inr.inj (e.injective h))⟩

def reverse : Layout N n k :=
  let flip : (Fin n ⊕ Fin n ⊕ Fin k) → (Fin n ⊕ Fin n ⊕ Fin k)
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr i) => .inr (.inr i)
  have hi : Function.Involutive flip := by
    rintro (i|i|i) <;> rfl
  hi.toPerm.trans e

def merge : Triple α n k ≃ᵐ (Fin N → α) :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin n → α))
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => α)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ⊕ Fin k => α)).symm).trans
    (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl α))

theorem merge_law (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (merge e) ((law μ n).prod ((law μ n).prod (law μ k))) (law μ N) := by
  have h₁ := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin k => μ)
  have h₂ := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n ⊕ Fin k => μ)
  have h₃ := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e
    (MeasurableEquiv.refl α) (fun _ => MeasurePreserving.id μ)
  exact h₃.comp (h₂.comp ((MeasurePreserving.id (law μ n)).prod h₁))

theorem merge_first (z : Triple α n k) (i) : merge e z (first e i) = z.1 i := by
  change Sum.elim z.1 (Sum.elim z.2.1 z.2.2) (e.symm (e (.inl i))) = _
  rw [e.symm_apply_apply]
  rfl

theorem merge_second (z : Triple α n k) (i) : merge e z (second e i) = z.2.1 i := by
  change Sum.elim z.1 (Sum.elim z.2.1 z.2.2) (e.symm (e (.inr (.inl i)))) = _
  rw [e.symm_apply_apply]
  rfl

theorem merge_last (z : Triple α n k) (i) : merge e z (last e i) = z.2.2 i := by
  change Sum.elim z.1 (Sum.elim z.2.1 z.2.2) (e.symm (e (.inr (.inr i)))) = _
  rw [e.symm_apply_apply]
  rfl

end Layout
end FengWangKac.Sharp.Ghost
