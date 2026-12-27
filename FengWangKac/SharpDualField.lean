import FengWangKac.SharpDualTest

/-! # Identifying the centered rows with the anisotropic dual cost -/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {N : ℕ} {a B : ℝ} {R : Configuration N → ℝ}
  {μ : Measure Velocity} {φ : Velocity → Velocity}

def response (μ : Measure Velocity) (φ : Velocity → Velocity) (y : Velocity) :=
  ∫ x, flux φ (x,y) ∂μ

def field (μ : Measure Velocity) (φ : Velocity → Velocity) (V : Configuration N) (j : Fin N) :=
  (↑(N-1):ℝ)⁻¹ • ∑ i ∈ univ.erase j, (flux φ (V i,V j) - response μ φ (V j))

theorem flux_measurable (hφ : Measurable φ) : Measurable (flux φ) := by
  have hz : Measurable (fun z : Velocity × Velocity => z.2-z.1) :=
    (continuous_snd.sub continuous_fst).measurable
  have hm := measurable_coulomb.comp (hz.prodMk
    ((hφ.comp measurable_snd).sub (hφ.comp measurable_fst)))
  simpa only [Function.comp_def,flux] using hm

theorem response_measurable [SFinite μ] (hφ : Measurable φ) :
    Measurable (response μ φ) :=
  ((flux_measurable hφ).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable

theorem field_measurable [SFinite μ] (hφ : Measurable φ) :
    Measurable (field (N := N) μ φ) := by
  refine measurable_pi_lambda _ (fun j => measurable_const.smul ?_)
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((flux_measurable hφ).comp ((measurable_pi_apply i).prodMk
    (measurable_pi_apply j))).sub ((response_measurable hφ).comp (measurable_pi_apply j))

theorem norm_le_raised (v p : Velocity) : ‖p‖ ≤ ‖raiseDual v p‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [raiseDual_sq,dualSq]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_mul_of_one_le_left (by positivity) (bracket_ge_one _))

theorem Estimate.flux_int (h : Estimate μ R a (lifted φ) B)
    (hφ : Measurable φ) (y : Velocity) :
    Integrable (fun x => flux φ (x,y)) μ := by
  have hm : Measurable (fun x : Velocity => (x,y)) := measurable_id.prodMk measurable_const
  exact (h.row y).mono ((flux_measurable hφ).comp hm).aestronglyMeasurable
    (ae_of_all _ fun x => norm_le_raised _ _)

theorem Estimate.normalized_eq (h : Estimate μ R a (lifted φ) B)
    (hφ : Measurable φ) (V : Configuration N) :
    normalized (centeredRows μ (lifted φ) V) =
      ∑ j, dualSq (V j) (field μ φ V j) := by
  rw [Ghost.normalized_eq]
  refine sum_congr rfl fun j _ => ?_
  have he := (raiseDual (V j)).integral_comp_comm (h.flux_int hφ (V j))
  rw [← raiseDual_sq,field,map_smul,map_sum]
  simp only [centeredRows,lifted,response,map_sub,← he]

def fieldCost (μ : Measure Velocity) (R : Configuration N → ℝ) (a : ℝ)
    (φ : Velocity → Velocity) (V : Configuration N) :=
  R V ^ a * inverseCube V * ∑ j, dualSq (V j) (field μ φ V j)

theorem Estimate.field_bound (h : Estimate μ R a (lifted φ) B) (hφ : Measurable φ) :
    Integrable (fieldCost μ R a φ) (law μ N) ∧
      (∫ V, fieldCost μ R a φ V ∂law μ N) ≤ B := by
  have he : weightedRows μ R a (lifted φ) = fieldCost μ R a φ := by
    funext V
    rw [weightedRows,fieldCost,h.normalized_eq hφ]
  rw [← he]
  exact ⟨h.integ,h.bound⟩

end FengWangKac.Sharp.DualFlux
