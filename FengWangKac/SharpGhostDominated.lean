import FengWangKac.SharpGhostSample

/-!
# Domination by the sum over swaps
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {n r : ℕ} {a : ℝ}


theorem signed_domination [IsProbabilityMeasure μ]
    {f g : (Fin n → α) × (Fin n → α) → ℝ}
    (hf : AEMeasurable f (doubleLaw μ n)) (hn : 0 ≤ᵐ[doubleLaw μ n] f)
    (hg : Integrable g (doubleLaw μ n))
    (h : ∀ᵐ z ∂doubleLaw μ n, (∑ s, f (exchange s z)) ≤ ∑ s, g (exchange s z)) :
    Integrable f (doubleLaw μ n) ∧
      (∫ z, f z ∂doubleLaw μ n) ≤ ∫ z, g z ∂doubleLaw μ n := by
  have hp : ∀ᵐ z ∂doubleLaw μ n, ∀ s, 0 ≤ f (exchange s z) :=
    ae_all_iff.mpr fun s => (exchange_law s).quasiMeasurePreserving.ae hn
  have hi : Integrable f (doubleLaw μ n) := by
    refine (integrable_finset_sum univ fun s _ =>
      (exchange_law s).integrable_comp_of_integrable hg).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hn,hp,h] with z hz hs he
    rw [Real.norm_of_nonneg hz]
    have hi := (single_le_sum (f := fun s => f (exchange s z))
      (fun i _ => hs i) (mem_univ ∅)).trans he
    have h₀ : exchange ∅ z = z := by
      apply Prod.ext <;> funext i <;> simp [exchange,mix]
    rwa [h₀] at hi
  exact ⟨hi,signed_comparison hi hg h⟩

end FengWangKac.Sharp.Ghost
