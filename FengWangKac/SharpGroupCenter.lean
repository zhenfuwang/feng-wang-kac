import FengWangKac.SharpGhostMoment
import Mathlib.Analysis.Convex.Integral

/-!
# Centering a Hilbert-valued sample by an independent copy
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {F : α → E}

theorem mean_power (x : E) (hf : Integrable F μ)
    (hi : Integrable (fun y => (‖x-F y‖^2)^r) μ) :
    (‖x - ∫ y, F y ∂μ‖^2)^r ≤ ∫ y, (‖x-F y‖^2)^r ∂μ := by
  simp_rw [← pow_mul] at hi ⊢
  have h₁ : Integrable (fun y => x-F y) μ := (integrable_const _).sub hf
  have h₂ := norm_integral_le_integral_norm (μ := μ) (fun y => x-F y)
  rw [integral_sub (integrable_const _) hf,integral_const,measureReal_univ_eq_one,one_smul] at h₂
  exact (pow_le_pow_left₀ (norm_nonneg _) h₂ (2*r)).trans
    ((convexOn_pow (𝕜 := ℝ) (2*r)).map_integral_le (continuous_pow _).continuousOn
      isClosed_Ici (ae_of_all _ fun _ => norm_nonneg _) h₁.norm hi)

theorem centered_moment (hf : Integrable F μ)
    (h : Moment (μ.prod μ) r (fun z => ‖F z.1-F z.2‖^2) B) :
    Moment μ r (fun x => ‖F x - ∫ y, F y ∂μ‖^2) B := by
  have hm : AEMeasurable (fun x => ‖F x - ∫ y, F y ∂μ‖^2) μ :=
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.aemeasurable.pow_const 2
  have he : ∀ᵐ x ∂μ, (‖F x - ∫ y, F y ∂μ‖^2)^r ≤ ∫ y, (‖F x-F y‖^2)^r ∂μ :=
    h.integ.prod_right_ae.mono fun x hi => mean_power (F x) hf hi
  have hi : Integrable (fun x => (‖F x - ∫ y, F y ∂μ‖^2)^r) μ := by
    refine h.integ.integral_prod_left.mono' (hm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [he] with x hx
    rwa [Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) _)]
  refine ⟨h.scale,ae_of_all _ (fun _ => sq_nonneg _),hm,hi,
    (integral_mono_ae hi h.integ.integral_prod_left he).trans ?_⟩
  exact (integral_prod _ h.integ).symm.trans_le h.bound

end FengWangKac.Sharp.Ghost
