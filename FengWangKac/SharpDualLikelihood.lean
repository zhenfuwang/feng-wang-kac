import FengWangKac.SharpLabelsRatio
import FengWangKac.SharpGroupBudget
import FengWangKac.SharpFirstMarginal

/-! # From particle densities to measurable likelihoods for row estimates -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {n : ℕ} {P R : Configuration n → ℝ} {f g W : Velocity → ℝ}

structure Likelihood (hf : PositiveDensity f) (P R : Configuration n → ℝ) : Prop where
  meas : Measurable R
  repr : labelRatio P f =ᵐ[law (hf.law : Measure Velocity) n] R
  pos : 0 ≤ᵐ[law (hf.law : Measure Velocity) n] R
  int : Integrable R (law (hf.law : Measure Velocity) n)
  mass : (∫ V, R V ∂law (hf.law : Measure Velocity) n) = 1

theorem likelihood_exists (hp : EntropyPair P (tensorDensity f)) (hf : PositiveDensity f) :
    ∃ R, Likelihood hf P R := by
  obtain ⟨hn,hi,he,_⟩ := ratio_properties hp hf
  have h := hi.aemeasurable
  refine ⟨h.mk _,h.measurable_mk,h.ae_eq_mk,?_,hi.congr h.ae_eq_mk,
    (integral_congr_ae h.ae_eq_mk).symm.trans he⟩
  filter_upwards [hn,h.ae_eq_mk] with V hv hV
  rw [← hV]
  exact hv

variable {hf : PositiveDensity f}

theorem Likelihood.integral (h : Likelihood hf P R) (x : Configuration n → ℝ) :
    (∫ V, R V * x V ∂law (hf.law : Measure Velocity) n) = ∫ V, x V * P V := by
  refine (integral_congr_ae ?_).trans ((ratio_integral (F := P) hf x).trans ?_)
  · filter_upwards [h.repr] with V hv
    rw [hv]
  · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem Likelihood.integrable (h : Likelihood hf P R) (x : Configuration n → ℝ) :
    Integrable (fun V => R V * x V) (law (hf.law : Measure Velocity) n) ↔
      Integrable (fun V => x V * P V) := by
  have he : (fun V => R V * x V) =ᵐ[law (hf.law : Measure Velocity) n]
      (fun V => labelRatio P f V * x V) := h.repr.symm.mul (Filter.EventuallyEq.rfl)
  rw [integrable_congr he]
  have ht : law (hf.law : Measure Velocity) n = weighted volume (tensorDensity f) :=
    (hf.tensor_law n).symm
  rw [ht,integrable_weighted (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le)]
  apply integrable_congr
  filter_upwards with V
  rw [labelRatio,← mul_assoc,mul_div_cancel₀ _ (tensorDensity_pos hf.pos V).ne',mul_comm]

theorem Likelihood.budget (h : Likelihood hf P R) (hn : 1 ≤ n) (hi : Integrable P)
    (hp : 0 ≤ᵐ[volume] P) (he : ExchangeableDensity P)
    (hg : g =ᵐ[volume] oneVelocity hn P) (ig : Integrable g)
    (hm : Measurable W) (hw : ∀ v, 0 ≤ W v) (h₀ : ∀ v, 0 ≤ g v)
    (ix : Integrable (fun v => W v * (g v + f v))) {D : ℝ}
    (bx : (∫ v, W v * (g v + f v)) ≤ D) :
    Integrable W (hf.law : Measure Velocity) ∧
    Budget (law (hf.law : Measure Velocity) n) R (fun i V => W (V i)) D := by
  have hu {u : Velocity → ℝ} (hu : Integrable u) (hn : ∀ v, 0 ≤ u v)
      (hl : ∀ v, u v ≤ g v + f v) :
      Integrable (fun v => W v * u v) ∧ (∫ v, W v * u v) ≤ D := by
    have hj (v) := mul_le_mul_of_nonneg_left (hl v) (hw v)
    have ht : Integrable (fun v => W v * u v) := by
      refine ix.mono' (hm.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (mul_nonneg (hw v) (hn v))]
      exact hj v
    exact ⟨ht,(integral_mono ht ix hj).trans bx⟩
  obtain ⟨ig',bg⟩ := hu ig h₀
    (fun v => le_add_of_nonneg_right (hf.pos v).le)
  obtain ⟨if',bf⟩ := hu hf.integrable (fun v => (hf.pos v).le)
    (fun v => le_add_of_nonneg_left (h₀ v))
  have ih : Integrable W (hf.law : Measure Velocity) ∧
      (∫ v, W v ∂(hf.law : Measure Velocity)) ≤ D := by
    change Integrable W (weighted volume f) ∧ (∫ v, W v ∂weighted volume f) ≤ D
    have hf' := ae_of_all volume (fun v => (hf.pos v).le)
    rw [integrable_weighted hf.integrable hf',integral_weighted hf.integrable hf']
    simp_rw [mul_comm (f _) (W _)]
    exact ⟨if',bf⟩
  have hl := First.label_moment hn hi hp he hg hm ig'
  refine ⟨ih.1,h.meas,h.pos,h.int,h.mass,fun i => eval_integrable ih.1 i,
    fun i => (eval_integral ih.1 i).trans_le ih.2,?_,?_⟩
  · intro i
    exact (h.integrable (fun V => W (V i))).mpr (hl i).1
  · intro i
    rw [h.integral (fun V => W (V i)),(hl i).2]
    exact bg

end FengWangKac.Sharp.DualFlux
