import FengWangKac.FluxMean
import FengWangKac.FluxCutoff

/-!
# Gaussian bounds and the two parts of the mean field

The large-velocity field is the sum of the contribution of the tail in
the second velocity and a term multiplied by the complementary cutoff
in the first velocity. The latter vanishes together with its derivative
on the closed low-velocity region.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {G H A K a : ℝ}

def bodyWeight (f : Velocity → ℝ) (R : ℝ) (w : Velocity) := fluxCutoff R w * f w

def tailWeight (f : Velocity → ℝ) (R : ℝ) (w : Velocity) := (1 - fluxCutoff R w) * f w

namespace FluxWeight

/-- One third of the Gaussian exponent pays for the second moment weight. -/
theorem of_gaussian (hm : AEStronglyMeasurable f volume) (hA : 0 ≤ A) (ha : 0 < a)
    (hf : ∀ᵐ w ∂volume, ‖f w‖ ≤ A * exp (-(3 * a) * ‖w‖ ^ 2)) :
    FluxWeight f (A * exp a / a) (2 * a) := by
  refine ⟨hm, by positivity, by positivity, ?_⟩
  filter_upwards [hf] with w hw
  have hb : bracket w ^ 2 ≤ exp (a * bracket w ^ 2) / a := by
    rw [le_div_iff₀ ha]
    linarith [add_one_le_exp (a * bracket w ^ 2)]
  calc
    _ ≤ A * exp (-(3 * a) * ‖w‖ ^ 2) * (exp (a * bracket w ^ 2) / a) :=
      mul_le_mul hw hb (by positivity) (by positivity)
    _ = A / a * exp (-(3 * a) * ‖w‖ ^ 2 + a * bracket w ^ 2) := by
      rw [exp_add]
      ring
    _ = _ := by
      rw [bracket_sq, show -(3 * a) * ‖w‖ ^ 2 + a * (1 + ‖w‖ ^ 2) =
        a + -(2 * a) * ‖w‖ ^ 2 by ring, exp_add]
      ring

theorem reduced (hg : FluxWeight f K (2 * a)) : FluxWeight f K a := by
  have ha : 0 < a := by linarith [hg.pos]
  refine ⟨hg.measurable, hg.nonneg, ha, ?_⟩
  filter_upwards [hg.bound] with w hw
  exact hw.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))) hg.nonneg)

theorem body (hg : FluxWeight f K a) (R : ℝ) : FluxWeight (bodyWeight f R) K a := by
  refine ⟨(fluxCutoff_smooth R).continuous.aestronglyMeasurable.mul hg.measurable,
    hg.nonneg, hg.pos, ?_⟩
  filter_upwards [hg.bound] with w hw
  rw [bodyWeight, norm_mul, Real.norm_of_nonneg (fluxCutoff_nonneg R w), mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (fluxCutoff_le_one R w)).trans hw

theorem tail (hg : FluxWeight f K a) (R : ℝ) : FluxWeight (tailWeight f R) K a := by
  refine ⟨(continuous_const.sub (fluxCutoff_smooth R).continuous).aestronglyMeasurable.mul
    hg.measurable, hg.nonneg, hg.pos, ?_⟩
  filter_upwards [hg.bound] with w hw
  rw [tailWeight, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (fluxCutoff_le_one R w)), mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (sub_le_self _ (fluxCutoff_nonneg R w))).trans hw

/-- The tail has a second Gaussian factor in the truncation radius. -/
theorem tail_gaussian (hg : FluxWeight f K (2 * a)) {R : ℝ} (hR : 0 < R) :
    FluxWeight (tailWeight f R) (K * (exp a * exp (-a * R ^ 2))) a := by
  have ht := hg.tail R
  have hK := hg.nonneg
  have ha := hg.reduced.pos
  refine ⟨ht.measurable, by positivity, ha, ?_⟩
  filter_upwards [ht.bound] with w hw
  by_cases h : bracket w ≤ R
  · rw [tailWeight, fluxCutoff_one h, sub_self, zero_mul, norm_zero, zero_mul]
    positivity
  have h₁ : R ^ 2 ≤ 1 + ‖w‖ ^ 2 := by
    rw [← bracket_sq]
    gcongr
    exact (not_le.mp h).le
  refine hw.trans ?_
  rw [mul_assoc K, ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_left h₁ ha.le])) hK

end FluxWeight

theorem smallMeanFlux_eq (f : Velocity → ℝ) (R : ℝ) :
    smallMeanFlux f R = fun v => fluxCutoff R v • weightedFlux f (bodyWeight f R) v := by
  funext v
  rw [smallMeanFlux, weightedFlux, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [smallFlux, bodyWeight]
  module

namespace FluxBounds

theorem largeMeanFlux_eq (h : FluxBounds f G H) (hg : FluxWeight f K a) (R : ℝ) :
    largeMeanFlux f R = fun v => weightedFlux f (tailWeight f R) v +
      (1 - fluxCutoff R v) • weightedFlux f (bodyWeight f R) v := by
  funext v
  have hb : Integrable (fun w => (1 - fluxCutoff R v) • bodyWeight f R w • collisionFlux f v w) :=
    (h.weighted_integrable (hg.body R) v).smul (1 - fluxCutoff R v)
  rw [largeMeanFlux, weightedFlux, weightedFlux, ← integral_smul,
    ← integral_add (h.weighted_integrable (hg.tail R) v) hb]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [largeFlux, tailWeight, bodyWeight]
  module

theorem weightedFlux_diff (h : FluxBounds f G H) {g : Velocity → ℝ} (hg : FluxWeight g K a) :
    Differentiable ℝ (weightedFlux f g) :=
  fun v => (h.weighted_derivative hg v).2.differentiableAt

theorem smallMeanFlux_diff (h : FluxBounds f G H) (hg : FluxWeight f K a) (R : ℝ) :
    Differentiable ℝ (smallMeanFlux f R) := by
  rw [smallMeanFlux_eq]
  exact (fluxCutoff_diff R).smul (h.weightedFlux_diff (hg.body R))

theorem largeMeanFlux_diff (h : FluxBounds f G H) (hg : FluxWeight f K a) (R : ℝ) :
    Differentiable ℝ (largeMeanFlux f R) := by
  rw [h.largeMeanFlux_eq hg]
  exact Differentiable.add (h.weightedFlux_diff (hg.tail R))
    (((fluxCutoff_diff R).const_sub 1).smul
      (h.weightedFlux_diff (hg.body R)))

theorem meanFlux_split (h : FluxBounds f G H) (hg : FluxWeight f K a) (R : ℝ) :
    meanFlux f = smallMeanFlux f R + largeMeanFlux f R := by
  funext v
  rw [Pi.add_apply, smallMeanFlux_eq, h.largeMeanFlux_eq hg, ← add_assoc, add_right_comm,
    ← add_smul, add_sub_cancel, one_smul, meanFlux, weightedFlux, weightedFlux,
    ← integral_add (h.weighted_integrable (hg.body R) v) (h.weighted_integrable (hg.tail R) v)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [bodyWeight, tailWeight, ← add_smul, ← add_mul, add_sub_cancel, one_mul]

private theorem divergence_add {X Y : Velocity → Velocity} {v : Velocity}
    (hX : DifferentiableAt ℝ X v) (hY : DifferentiableAt ℝ Y v) :
    velocityDivergence (X + Y) v = velocityDivergence X v + velocityDivergence Y v := by
  rw [velocityDivergence, velocityDivergence, velocityDivergence, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hx : DifferentiableAt ℝ (fun w => X w k) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hX
  have hy : DifferentiableAt ℝ (fun w => Y w k) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp v hY
  simp only [Pi.add_apply, PiLp.add_apply, _root_.gradient, fderiv_fun_add hx hy, map_add]

theorem meanDefect_split (h : FluxBounds f G H) (hg : FluxWeight f K a) (R : ℝ) (v : Velocity) :
    meanDefect f v = smallMeanDefect f R v + largeMeanDefect f R v := by
  rw [meanDefect, h.meanFlux_split hg R,
    divergence_add (h.smallMeanFlux_diff hg R v) (h.largeMeanFlux_diff hg R v),
    Pi.add_apply, inner_add_left, smallMeanDefect, largeMeanDefect]
  ring

end FluxBounds

end FengWangKac
