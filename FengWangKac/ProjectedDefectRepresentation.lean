import FengWangKac.ProjectedDefectCoefficients

/-!
# The affine coefficients on good configurations

Dividing the spread by N gives the scalar second moment minus the dot
product of the weighted center and the weighted first moment. On the
good region the regularized coefficients therefore recover exactly the
parallel projection, on a whole neighborhood of the configuration.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.ProjectedDefect

variable {N : ℕ} {V : Configuration N} {c δ : ℝ}

theorem weightedSpread_eq (hN : 0 < N) (V : Configuration N) :
    weightedSpread V = (∑ i, particleWeights V i * ‖V i‖ ^ 2) -
      ⟪velocityCenter V, ∑ i, particleWeights V i • V i⟫_ℝ := by
  let b := velocityCenter V
  have hs : (∑ i, particleWeights V i * ⟪V i - b, b⟫_ℝ) = 0 := by
    simp only [← real_inner_smul_left, ← sum_inner]
    exact (congrArg (fun x => ⟪x,b⟫_ℝ) (centered_sum_zero hN (particleWeights_pos V) V)).trans
      (inner_zero_left _)
  change (∑ i, particleWeights V i * ‖V i - b‖ ^ 2) = _ - ⟪b, _⟫_ℝ
  simp only [← real_inner_self_eq_norm_sq, inner_sub_right, mul_sub, sum_sub_distrib]
  rw [hs, sub_zero]
  simp only [inner_sub_left, mul_sub, sum_sub_distrib, inner_sum, real_inner_smul_right]

private theorem center_average (J : Velocity → Velocity) (hN : 0 < N)
    (hc : 0 < c) (hm : c / 2 ≤ weightTotal V / N) :
    center c (average J V) = velocityCenter V := by
  rw [center, average_eq]
  dsimp only
  rw [reciprocal_eq hc hm, smul_smul, inv_div,
    div_mul_eq_mul_div, mul_inv_cancel₀ (by positivity : (N : ℝ) ≠ 0), one_div]
  rfl

private theorem spread_average (J : Velocity → Velocity) (hN : 0 < N)
    (hc : 0 < c) (hm : c / 2 ≤ weightTotal V / N) :
    spread c (average J V) = weightedSpread V / N := by
  rw [spread, center_average J hN hc hm, average_eq, weightedSpread_eq hN]
  dsimp only
  rw [real_inner_smul_right, sub_div, div_eq_inv_mul (⟪_, _⟫_ℝ)]

theorem coeff_eq (f : Velocity → ℝ) (R : ℝ) (hN : 0 < N)
    (hc : 0 < c) (hm : c / 2 ≤ weightTotal V / N) (hv : c / 2 ≤ weightedSpread V / N) :
    coeff c (smallMeanFlux f R) V =
      (testShift V (smallFluxTest f R V), testSlope V (smallFluxTest f R V)) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have he : slope c (average (smallMeanFlux f R) V) = testSlope V (smallFluxTest f R V) := by
    rw [slope, spread_average _ hN hc hm, center_average _ hN hc hm, reciprocal_eq hc hv,
      testSlope_smallFluxTest f R V hN, slopeNumerator, average_eq]
    dsimp only
    rw [real_inner_smul_right, ← div_eq_inv_mul, ← div_eq_inv_mul, ← sub_div,
      div_div_div_cancel_right₀ hn, div_eq_inv_mul]
  rw [coeff, coefficients, he, center_average _ hN hc hm, average_eq]
  dsimp only
  rw [reciprocal_eq hc hm, ← smul_neg, smul_smul, inv_div, div_mul_eq_mul_div,
    mul_inv_cancel₀ hn, one_div, testShift_smallFluxTest]

/-- The update in the tested particle variable preserves both strict gaps locally. -/
theorem coeff_local {f : Velocity → ℝ} (R : ℝ) (hN : 0 < N)
    (hc : 0 < c) (hm : MacroCoercive f c δ) (hV : V ∈ goodConfigurations f δ N) (i : Fin N) :
    (fun W => parallelFlux f R W i) =ᶠ[𝓝 V] fun W =>
      weight (W i) • (coeff c (smallMeanFlux f R) W).1 +
        (coeff c (smallMeanFlux f R) W).2 • weight (W i) • W i := by
  obtain ⟨h₁,h₂⟩ := hm.good hN hV
  have hs : c ≤ weightedSpread V / N :=
    (le_div_iff₀ (by positivity : 0 < (N : ℝ))).mpr (weightedSpread_lower hN h₂)
  have ha : Continuous (fun W : Configuration N => weightTotal W / N) :=
    contDiff_weightTotal.continuous.div_const _
  have hb : Continuous (fun W : Configuration N => weightedSpread W / N) :=
    (contDiff_weightedSpread hN).continuous.div_const _
  have ht : c / 2 < weightTotal V / N := (half_lt_self hc).trans_le h₁
  filter_upwards [ha.continuousAt.eventually (Ioi_mem_nhds ht),
    hb.continuousAt.eventually (Ioi_mem_nhds ((half_lt_self hc).trans_le hs))] with W hw hv
  rw [coeff_eq f R hN hc hw.le hv.le, parallelFlux, parallelTest_apply, particleWeights, smul_add]
  simp only [smul_comm (weight (W i)) (testSlope W _)]

end FengWangKac.ProjectedDefect
