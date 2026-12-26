import FengWangKac.SharpGroupEnvelope

/-!
# Rows of a centered pair test under an independent product law
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : α → E} {U : α × α → E}

omit [NormedSpace ℝ E] in
theorem eval_integrable (hu : Integrable u μ) (i : Fin n) :
    Integrable (fun X => u (X i)) (law μ n) :=
  (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable hu

theorem eval_integral (hu : Integrable u μ) (i : Fin n) :
    (∫ X, u (X i) ∂law μ n) = ∫ x, u x ∂μ := by
  have hp := measurePreserving_eval (fun _ : Fin n => μ) i
  have hm : AEStronglyMeasurable u ((law μ n).map (fun X => X i)) := by
    rw [hp.map_eq]
    exact hu.aestronglyMeasurable
  rw [← integral_map hp.measurable.aemeasurable hm,hp.map_eq]

omit [NormedSpace ℝ E] in
theorem repeated_integrable (hu : Integrable u μ) (n : ℕ) :
    Integrable (value (repeated n u)) (law μ n) :=
  integrable_finset_sum univ (fun i _ => eval_integrable hu i)

theorem repeated_integral (hu : Integrable u μ) (n : ℕ) :
    (∫ X, value (repeated n u) X ∂law μ n) = n • ∫ x, u x ∂μ := by
  unfold value repeated
  rw [integral_finset_sum _ fun i _ => eval_integrable hu i]
  simp_rw [eval_integral hu]
  simp

def rowSum (μ : Measure α) (U : α × α → E) (X : Fin n → α) (y : α) :=
  ∑ i, (U (X i,y) - ∫ x, U (x,y) ∂μ)

theorem rowSum_eq {y : α} (hi : Integrable (fun x => U (x,y)) μ) (X : Fin n → α) :
    rowSum μ U X y =
      value (repeated n (fun x => U (x,y))) X -
        ∫ Y, value (repeated n (fun x => U (x,y))) Y ∂law μ n := by
  rw [repeated_integral hi]
  simp only [rowSum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,value,repeated]

theorem rowSum_measurable (h : StronglyMeasurable U) (n : ℕ) :
    StronglyMeasurable (fun z : (Fin n → α) × α => rowSum μ U z.1 z.2) :=
  Finset.stronglyMeasurable_fun_sum
    (f := fun i (z : (Fin n → α) × α) => U (z.1 i,z.2) - ∫ x, U (x,z.2) ∂μ)
    univ fun i _ => (h.comp_measurable
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).sub
      (h.integral_prod_left'.comp_measurable measurable_snd)

end FengWangKac.Sharp.Ghost
