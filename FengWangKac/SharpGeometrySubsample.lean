import FengWangKac.SharpGeometryInverse

/-!
# Inverse moments on arbitrary deterministic groups of labels

An embedding lists the chosen labels in any order. The restricted
configuration retains its independent product law.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {N m : ℕ} {l L b : ℝ}

private theorem restrict_law {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (p : Fin N → Prop) [DecidablePred p] (e : Fin m ≃ Subtype p) :
    MeasurePreserving (fun V : Fin N → α => fun i => V (e i)) (law μ N) (law μ m) := by
  let μ₁ := Measure.pi fun _ : Subtype p => μ
  let μ₂ := Measure.pi fun _ : {i : Fin N // ¬p i} => μ
  have h : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p)
      (law μ N) (μ₁.prod μ₂) := measurePreserving_piEquivPiSubtypeProd (fun _ => μ) p
  have h' := measurePreserving_arrowCongr' (fun _ : Subtype p => μ) (fun _ : Fin m => μ)
    e.symm (MeasurableEquiv.refl α) (fun _ => MeasurePreserving.id μ)
  have hp := measurePreserving_fst (μ := μ₁) (ν := μ₂)
  have h₀ : MeasurePreserving (fun V : Fin N → α => fun j : Subtype p => V j)
      (law μ N) μ₁ := hp.comp h
  exact h'.comp h₀

theorem subsample_law {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (σ : Fin m ↪ Fin N) :
    MeasurePreserving (fun V : Fin N → α => V ∘ σ) (law μ N) (law μ m) :=
  restrict_law μ (fun i => i ∈ Set.range σ) (Equiv.ofInjective σ σ.injective)

theorem ell_subsample (hl : 0 < l) (hL : 0 < L) (hb : 0 < b) (hm : 8*(b+4) ≤ m)
    {f : Velocity → ℝ} (hf : GaussianProfile l L f) (σ : Fin m ↪ Fin N) :
    let μ := (hf.toPositiveDensity.law : Measure Velocity)
    (∀ᵐ V ∂law μ N, 0 < ell (V ∘ σ)) ∧
    Integrable (fun V => ell (V ∘ σ) ^ (-b)) (law μ N) ∧
    (∫ V, ell (V ∘ σ) ^ (-b) ∂law μ N) ≤ ellCost l L b := by
  intro μ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (hf.toPositiveDensity.law : Measure Velocity))
  have hp := subsample_law μ σ
  obtain ⟨ha,hi,he⟩ := ell_moment hl hL hb hm hf
  refine ⟨hp.quasiMeasurePreserving.ae ha,hp.integrable_comp_of_integrable hi,?_⟩
  refine le_trans (le_of_eq ?_) he
  exact (integral_map hp.measurable.aemeasurable
    ((measurable_ell (N := m)).pow_const (-b)).aestronglyMeasurable).symm.trans
      (by rw [hp.map_eq])

end FengWangKac.Sharp
