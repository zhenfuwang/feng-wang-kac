import FengWangKac.SharpTailBounds
import FengWangKac.KacFisherPropagationSolution

/-!
# Finite Fisher cost without fixing the energy at time zero

Smoothing need not preserve the second moment exactly. A Gaussian
profile and the logarithmic gradient bound suffice to control the
initial Fisher cost of every tensor power.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.Sharp
open KacFisherPropagation

variable {N : ℕ} {l L U H : ℝ} {P : Configuration N → ℝ} {f : Velocity → ℝ}

theorem PowerEnvelope.energy_integrable (hP : PowerEnvelope l L P)
    (hl : 0 < l) (hL : 0 < L) (hn : 0 < N) :
    Integrable (fun V => energy V * P V) := by
  have hd := hP.weighted_integrable hP hl hL hn le_rfl (powerMax_gt_one hl hL).le
  refine hd.mono' (continuous_energy.aestronglyMeasurable.mul hP.integrable.aestronglyMeasurable) ?_
  filter_upwards [hP.power_one P,hP.pos] with V hv hw
  have he := (Nat.cast_nonneg N).trans (energy_ge_count V)
  rw [Real.norm_of_nonneg (mul_nonneg he hw.le),hv]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (energy V)]) hw.le

theorem tensor_regular (hc : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (tensorDensity (N := N) f) :=
  contDiff_prod (t := univ) (f := fun (j : Fin N) (V : Configuration N) => f (V j))
    fun j _ => hc.comp (contDiff_apply ℝ Velocity j)

theorem tensor_fisher_cost_of_gradient (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : ∀ v, ‖logGradient f v‖ ≤ U * bracket v) (hn : 0 < N) :
    Integrable (totalCost (tensorDensity (N := N) f)) := by
  have hv := product_envelope hl hL hf hc.continuous N
  have hi := hv.energy_integrable (lt_min hl zero_lt_one)
    (zero_lt_one.trans (envelopeCost_gt_one l hL)) hn
  have ht := tensor_regular (N := N) hc
  have hp := tensorDensity_pos (N := N) hf.pos
  have hlog : ContDiff ℝ 1 (logTensor (N := N) f) := ht.log (fun V => (hp V).ne')
  refine (hi.const_mul (U^2)).mono'
    (totalCost_continuous_one ht hp).aestronglyMeasurable ?_
  filter_upwards with V
  have h₀ : 0 ≤ totalCost (tensorDensity f) V :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hp V).le
  rw [Real.norm_of_nonneg h₀,← mul_assoc,energy,mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hg : projectGradient (injectionAt i) (log ∘ tensorDensity f) V = productScore f V i := by
    rw [show productScore f V i = _ from (particleGradient_logTensor hf.pos V i).symm,
      particleGradient_eq (hlog.differentiable le_rfl V)]
    rfl
  rw [cost,hg,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hb (V i)) 2) (hp V).le

theorem tensor_fisher_cost (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : FluxBounds f U H) (hn : 0 < N) :
    Integrable (totalCost (tensorDensity (N := N) f)) :=
  tensor_fisher_cost_of_gradient hl hL hf hc hb.gradient hn

end FengWangKac.Sharp
