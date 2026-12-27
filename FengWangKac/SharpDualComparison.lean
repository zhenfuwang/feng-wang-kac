import FengWangKac.SharpDualLoss

/-!
# Cost of replacing a test by a compensating field

Only the two weighted dual costs and the power dissipation enter the
comparison. The integrability of the difference follows at the same time.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Rosenthal Ghost

variable {n : ℕ} {P R : Configuration n → ℝ} {f : Velocity → ℝ}
  {A C D : Configuration n → Configuration n} {hf : PositiveDensity f} {p : ℝ}

theorem continuous_pairing :
    Continuous (fun z : Configuration n × Configuration n => pairing z.1 z.2) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).inner ((continuous_apply i).comp continuous_snd)

theorem product_ac (hf : PositiveDensity f) (n : ℕ) :
    law (hf.law : Measure Velocity) n ≪ volume := by
  rw [show law (hf.law : Measure Velocity) n = weighted volume (tensorDensity f) from
    (hf.tensor_law n).symm,weighted]
  exact withDensity_absolutelyContinuous _ _

theorem Estimate.expense_bound {a B : ℝ} {μ : Measure Velocity} {φ : Velocity → Velocity}
    (h : Estimate μ R a (lifted φ) B) (hφ : Measurable φ) :
    Integrable (expense R a (field μ φ)) (law μ n) ∧
    (∫ V, expense R a (field μ φ) V ∂law μ n) ≤ B := by
  have he : expense R a (field μ φ) = fieldCost μ R a φ := by
    funext V
    rw [expense,dualCost,fieldCost,mul_assoc]
  rw [he]
  exact h.field_bound hφ

def difference (A C D : Configuration n → Configuration n) (V : Configuration n) :=
  pairing (A V) (C V) - pairing (A V) (D V)

theorem Likelihood.compare (h : Likelihood hf P R) (hn : 0 < n) (hp : 1 ≤ p)
    (ha : AEMeasurable A volume) (hc : Measurable C) (hd : Measurable D)
    (hi : Integrable (powerLossDensity P (tensorDensity f) A p))
    (he : ∀ᵐ V ∂law (hf.law : Measure Velocity) n,
      0 < ell V ∧ modeSum V (C V) = modeSum V (D V))
    (ic : Integrable (expense R (2-p) C) (law (hf.law : Measure Velocity) n))
    (id : Integrable (expense R (2-p) D) (law (hf.law : Measure Velocity) n)) :
    Integrable (fun V => difference A C D V * P V) ∧
    (∫ V, difference A C D V * P V)^2 ≤ 56 * First.loss P f A p *
      ((∫ V, expense R (2-p) C V ∂law (hf.law : Measure Velocity) n) +
       (∫ V, expense R (2-p) D V ∂law (hf.law : Measure Velocity) n)) := by
  let μ := law (hf.law : Measure Velocity) n
  have hm := ha.mono_ac (product_ac hf n)
  have hu : AEMeasurable (fun V => R V * difference A C D V) μ := by
    have mC := continuous_pairing.measurable.comp_aemeasurable (hm.prodMk hc.aemeasurable)
    have mD := continuous_pairing.measurable.comp_aemeasurable (hm.prodMk hd.aemeasurable)
    exact h.meas.aemeasurable.mul (mC.sub mD)
  obtain ⟨ia,hx⟩ := h.action_eq hi
  rw [← h.integrable,← h.integral,← hx,← integral_const_mul,← integral_add ic id]
  refine integral_cauchy_of_measurable (ia.const_mul _) hu (ic.add'' id) ?_
  filter_upwards [he,h.pos] with V hv hV
  exact ⟨mul_nonneg (by norm_num) (action_nonneg hV _ _),
    add_nonneg (expense_nonneg hV _ _) (expense_nonneg hV _ _),
    weighted_balance hn hp hv.1 hV hv.2 A⟩

end FengWangKac.Sharp.DualFlux
