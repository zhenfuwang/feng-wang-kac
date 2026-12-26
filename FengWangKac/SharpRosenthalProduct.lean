import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Resampling coordinates under a finite product law
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {m : ℕ} {μ : Measure α}

abbrev law (μ : Measure α) (m : ℕ) := Measure.pi (fun _ : Fin m => μ)

def mix (s : Finset (Fin m)) (X Y : Fin m → α) (i : Fin m) :=
  if i ∈ s then Y i else X i

theorem mix_measurable (s : Finset (Fin m)) :
    Measurable (fun z : (Fin m → α) × (Fin m → α) => mix s z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ s
  · simpa only [mix,if_pos hi] using (measurable_pi_apply i).comp
      (measurable_snd (α := Fin m → α) (β := Fin m → α))
  simpa only [mix,if_neg hi] using (measurable_pi_apply i).comp
    (measurable_fst (α := Fin m → α) (β := Fin m → α))

variable [IsProbabilityMeasure μ]

theorem mix_law (s : Finset (Fin m)) :
    MeasurePreserving (fun z => mix s z.1 z.2) ((law μ m).prod (law μ m)) (law μ m) := by
  refine ⟨mix_measurable _,(Measure.pi_eq fun t ht => ?_).symm⟩
  let A := fun i => if i ∈ s then Set.univ else t i
  let B := fun i => if i ∈ s then t i else Set.univ
  have he : (fun z : (Fin m → α) × (Fin m → α) => mix s z.1 z.2) ⁻¹' (Set.univ.pi t) =
      (Set.univ.pi A) ×ˢ (Set.univ.pi B) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
    constructor
    · intro hz
      constructor
      · intro i
        by_cases h : i ∈ s
        · simp [A,h]
        simpa [A,h,mix] using hz i
      intro i
      by_cases h : i ∈ s
      · simpa [B,h,mix] using hz i
      simp [B,h]
    intro hz i
    by_cases h : i ∈ s
    · simpa [B,h,mix] using hz.2 i
    simpa [A,h,mix] using hz.1 i
  rw [Measure.map_apply (mix_measurable _) (MeasurableSet.univ_pi ht),he,
    Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [A,B,h]

theorem integral_mix (s : Finset (Fin m)) {g : (Fin m → α) → ℝ}
    (hi : Integrable g (law μ m)) :
    (∫ X, g X ∂law μ m) = ∫ X, ∫ Y, g (mix s X Y) ∂law μ m ∂law μ m := by
  have hp := mix_law (μ := μ) s
  have h := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable g (Measure.map _ _) from hp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hp.map_eq] at h
  exact h.trans (integral_prod _ (hp.integrable_comp_of_integrable hi))

theorem integral_refresh (i : Fin m) {g : (Fin m → α) → ℝ}
    (hi : Integrable g (law μ m)) (hg : Measurable g) :
    (∫ X, g X ∂law μ m) = ∫ X, ∫ y, g (Function.update X i y) ∂μ ∂law μ m := by
  rw [integral_mix {i} hi]
  apply integral_congr_ae
  filter_upwards with X
  have he (Y : Fin m → α) : mix {i} X Y = Function.update X i (Y i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [mix]
    simp [mix,h]
  have hp := measurePreserving_eval (fun _ : Fin m => μ) i
  have hm : Measurable (fun y => g (Function.update X i y)) :=
    hg.comp (measurable_update _)
  simp_rw [he]
  exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])

end FengWangKac.Sharp.Rosenthal
