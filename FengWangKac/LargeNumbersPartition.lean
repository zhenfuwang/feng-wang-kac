import FengWangKac.LargeNumbersPivot

/-!
# The full partition function for Lemma 5.11

A measure-preserving insertion map and Fubini integrate out the fixed
particle. Each of the N terms is treated in its own coordinates.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

variable {N : ℕ} {f : Velocity → ℝ} {G H B R K c M a D : ℝ}

private theorem conditional_partition (e : ExponentialEnergy f c M) (i : Fin (N + 1))
    {U : Configuration (N + 1) → ℝ} (hm : Measurable U)
    (hU : ∀ v, Integrable (fun W => exp (U (insertVelocity i v W)) * tensorDensity f W) ∧
      (∫ W, exp (U (insertVelocity i v W)) * tensorDensity f W) ≤ B) (hB : 0 ≤ B) :
    Integrable (fun V => bracket (V i) ^ 2 * exp (U V) * tensorDensity f V) ∧
      (∫ V, bracket (V i) ^ 2 * exp (U V) * tensorDensity f V) ≤ (M / c) * B := by
  let A (V : Configuration (N + 1)) := bracket (V i) ^ 2 * exp (U V) * tensorDensity f V
  let E : Velocity × Configuration N ≃ᵐ Configuration (N + 1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) i).symm
  have hE : MeasurePreserving E := (volume_preserving_piFinSuccAbove (fun _ => Velocity) i).symm
  let Y (v : Velocity) (W : Configuration N) := exp (U (insertVelocity i v W)) * tensorDensity f W
  let Wt (v : Velocity) := bracket v ^ 2 * f v
  have heq (v : Velocity) (W : Configuration N) : (A ∘ E) (v,W) = Wt v * Y v W := by
    change A (insertVelocity i v W) = _
    unfold A Wt Y
    rw [tensorDensity_insertVelocity, insertVelocity_same]
    ring
  have hm' : Measurable (fun V : Configuration (N + 1) => bracket (V i) ^ 2) := by
    simp only [bracket_sq]
    fun_prop
  have hA : AEStronglyMeasurable A volume :=
    (hm'.mul hm.exp).aestronglyMeasurable.mul
      (tensorDensity_integrable e.density_integrable).aestronglyMeasurable
  have hAE : AEStronglyMeasurable (A ∘ E) (volume.prod volume) :=
    hA.comp_measurePreserving hE
  have hbound : ∀ᵐ v ∂volume, (∫ W, ‖(A ∘ E) (v,W)‖) ≤ Wt v * B := by
    filter_upwards [e.nonneg] with v hv
    have hw : 0 ≤ Wt v := mul_nonneg (sq_nonneg _) hv
    have he : (fun W => ‖(A ∘ E) (v,W)‖) =ᵐ[volume] fun W => Wt v * Y v W := by
      filter_upwards [tensorDensity_nonneg_ae (N := N) e.nonneg] with W hW
      rw [heq, Real.norm_of_nonneg (mul_nonneg hw (mul_nonneg (exp_pos _).le hW))]
    rw [integral_congr_ae he, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hU v).2 hw
  have iAE : Integrable (A ∘ E) (volume.prod volume) := by
    apply (integrable_prod_iff hAE).mpr
    constructor
    · filter_upwards with v
      simp_rw [heq]
      exact (hU v).1.const_mul _
    · apply (e.second_moment.1.mul_const B).mono' hAE.norm.integral_prod_right'
      filter_upwards [hbound] with v hv
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hv
  have iA : Integrable A := (hE.integrable_comp_emb E.measurableEmbedding).mp iAE
  refine ⟨iA, ?_⟩
  change (∫ V, A V) ≤ _
  rw [← hE.integral_comp' A]
  change (∫ p, (A ∘ E) p ∂(volume.prod volume)) ≤ _
  rw [integral_prod _ iAE]
  refine (integral_mono_ae iAE.integral_prod_left (e.second_moment.1.mul_const B) ?_).trans ?_
  · filter_upwards [hbound] with v hv
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans hv)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right e.second_moment.2 hB

/-- The energy-weighted estimate for one particle after integrating the pivot. -/
theorem FluxBounds.single_smallFlux_partition (h : FluxBounds f G H)
    (e : ExponentialEnergy f c M)
    (s : SquareScale (centeredFluxBound G H c M) c M K a D) (R : ℝ) (i : Fin N) :
    let U := singleTestExponent K (squareTilt D) (smallFluxTest f R) i
    Integrable (fun V => bracket (V i) ^ 2 * exp (U V) * tensorDensity f V) ∧
      (∫ V, bracket (V i) ^ 2 * exp (U V) * tensorDensity f V) ≤
        (M / c) * fixedPartitionBound (centeredFluxBound G H c M) D := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    intro U
    have hm : Measurable U :=
      (measurable_const.mul ((h.measurable_smallFluxTest e.density_integrable R i).norm.pow_const 2)
        ).indicator measurableSet_lowEnergy
    exact conditional_partition e i hm (h.fixed_smallFlux_partition e s R i)
      (fixedPartitionBound_pos _ _).le

theorem measurable_testSquare {C : Configuration N → Configuration N}
    (hc : ∀ i, Measurable (fun V => C V i)) : Measurable (testSquare C) := by
  have hm : Continuous bracket := by unfold bracket; fun_prop
  unfold testSquare
  simp only [particleWeights, weight, inv_inv]
  exact measurable_fun_sum _ fun i _ =>
    ((hm.measurable.comp (measurable_pi_apply i)).pow_const 3).mul ((hc i).norm.pow_const 2)

theorem testSquare_nonneg (C : Configuration N → Configuration N) (V : Configuration N) :
    0 ≤ testSquare C V :=
  sum_nonneg fun i _ => mul_nonneg (inv_nonneg.mpr (particleWeights_pos V i).le) (sq_nonneg _)

/-- The partition function bound in Lemma 5.11, uniform in N and R. -/
theorem FluxBounds.smallFlux_partition (h : FluxBounds f G H)
    (e : ExponentialEnergy f c M)
    (s : SquareScale (centeredFluxBound G H c M) c M K a D)
    (hN : 0 < N) (hK : 0 < K) (hR : 0 < R) :
    let U := jointTestExponent K (squareTilt D) R (smallFluxTest (N := N) f R)
    Integrable (fun V => exp (U V) * tensorDensity f V) ∧
      (∫ V, exp (U V) * tensorDensity f V) ≤
        (M / c) * fixedPartitionBound (centeredFluxBound G H c M) D := by
  intro U
  have hD := s.scale_pos
  have hn : (0 : ℝ) < N := by positivity
  let C := smallFluxTest (N := N) f R
  let A (i : Fin N) (V : Configuration N) :=
    bracket (V i) ^ 2 * exp (singleTestExponent K (squareTilt D) C i V) * tensorDensity f V
  have iA : ∀ i ∈ univ, Integrable (A i) := fun i _ => (h.single_smallFlux_partition e s R i).1
  have iB := (integrable_finset_sum _ iA).div_const (N : ℝ)
  have hU : Measurable U :=
    (measurable_const.mul (measurable_testSquare (h.measurable_smallFluxTest
      e.density_integrable R))).indicator measurableSet_lowEnergy
  have hb : 0 < squareTilt D := by unfold squareTilt; positivity
  have hdom : ∀ᵐ V ∂volume, ‖exp (U V) * tensorDensity f V‖ ≤ (∑ i, A i V) / N := by
    filter_upwards [tensorDensity_nonneg_ae (N := N) e.nonneg] with V hv
    have hj := energy_weighted_jensen hN hK hb hR
      (C := C) (fun _ _ hi => smallFluxTest_zero hR hi) V
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hv)]
    simpa only [div_mul_eq_mul_div, sum_mul, A, U, C] using
      mul_le_mul_of_nonneg_right hj hv
  have iT := tensorDensity_integrable (N := N) e.density_integrable
  have iu := iB.mono' (hU.exp.aestronglyMeasurable.mul iT.aestronglyMeasurable) hdom
  refine ⟨iu, (integral_mono_ae iu iB (hdom.mono fun _ hx => (le_abs_self _).trans hx)).trans ?_⟩
  rw [integral_div, integral_finset_sum _ iA, div_le_iff₀ hn]
  refine (sum_le_sum (fun i _ => (h.single_smallFlux_partition e s R i).2)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end FengWangKac
