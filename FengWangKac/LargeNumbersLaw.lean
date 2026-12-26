import FengWangKac.LargeNumbersPartition

/-!
# Law of large numbers for the truncated flux (Lemma 5.11)

The bound depends on the energy threshold, the log-gradient and log-Hessian
bounds, and the exponential moment constants. It holds for every particle
density of finite relative entropy supported on the low-energy set.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

variable {N : ℕ} {F P : Configuration N → ℝ} {R K B b : ℝ}

/-- The exponential partition function and finite entropy imply integrability
of a nonnegative test against the first density. -/
theorem EntropyPair.integrable_nonneg_test (h : EntropyPair F P)
    {u : Configuration N → ℝ} (hm : Measurable u) (hu : ∀ V, 0 ≤ u V)
    (iz : Integrable (fun V => exp (u V) * P V)) :
    Integrable (fun V => u V * F V) := by
  refine (h.integrable.add iz).mono'
    (hm.aestronglyMeasurable.mul h.integrable_left.aestronglyMeasurable) ?_
  filter_upwards [h.nonneg, h.pos] with V hf hp
  rw [Real.norm_of_nonneg (mul_nonneg (hu V) hf), Pi.add_apply, entropyDensity]
  rcases hf.eq_or_lt with hz | hf
  · simpa [← hz] using (mul_pos (exp_pos (u V)) hp).le
  have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (u V - log (F V / P V))) hf.le
  rw [exp_sub, exp_log (div_pos hf hp), div_div_eq_mul_div,
    div_mul_cancel₀ _ hf.ne'] at hl
  linarith only [hl, hf]

/-- Transfer a uniform partition bound to the weighted sum of squares. -/
theorem EntropyPair.testSquare_estimate (h : EntropyPair F P)
    (hN : 0 < N) (hK : 0 < K) (hR : 0 < R) (hb : 0 < b)
    {C : Configuration N → Configuration N} (hc : ∀ i, Measurable (fun V => C V i))
    (hsupp : ∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy K N)
    (iz : Integrable (fun V => exp (jointTestExponent K b R C V) * P V))
    (hz : (∫ V, exp (jointTestExponent K b R C V) * P V) ≤ B) :
    Integrable (fun V => testSquare C V * F V) ∧
    (∫ V, testSquare C V * F V) / N ≤
      (2 * K / b * (1 + B)) * R * (normalizedEntropy F P + 1 / N) := by
  let u := jointTestExponent K b R C
  let z := ∫ V, exp (u V) * P V
  let r := b / (2 * K * R)
  have hr : 0 < r := by unfold r; positivity
  have hn : (0 : ℝ) < N := by positivity
  have hm : Measurable u :=
    (measurable_const.mul (measurable_testSquare hc)).indicator measurableSet_lowEnergy
  have hu (V : Configuration N) : 0 ≤ u V :=
    Set.indicator_nonneg (fun V _ => mul_nonneg hr.le (testSquare_nonneg C V)) V
  have iu := h.integrable_nonneg_test hm hu iz
  have he : (fun V => u V * F V) =ᵐ[volume] fun V => r * (testSquare C V * F V) := by
    filter_upwards [hsupp] with V hv
    by_cases hV : F V = 0
    · simp [hV]
    · simp only [u, r, jointTestExponent, Set.indicator_of_mem (hv hV), mul_assoc]
  have iq : Integrable (fun V => testSquare C V * F V) := by
    refine (iu.div_const r).congr ?_
    filter_upwards [he] with V hv
    rw [hv, mul_div_cancel_left₀ _ hr.ne']
  have hz' : 1 ≤ z := by
    rw [← h.reference_mass]
    refine integral_mono_ae h.integrable_right iz ?_
    exact h.pos.mono fun V hv => le_mul_of_one_le_left hv.le (one_le_exp (hu V))
  have hB := (zero_le_one.trans hz').trans hz
  have hlog : log z ≤ B := (log_le_sub_one_of_pos (zero_lt_one.trans_le hz')).trans
    ((sub_le_self z zero_le_one).trans hz)
  have hv := h.donsker_varadhan hN iu iz
  rw [integral_congr_ae he, integral_const_mul] at hv
  refine ⟨iq, ?_⟩
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [← mul_div_assoc]
  calc
    _ ≤ (N * normalizedEntropy F P + B) / N :=
      div_le_div_of_nonneg_right (hv.trans (add_le_add le_rfl hlog)) hn.le
    _ ≤ (1 + B) * (normalizedEntropy F P + 1 / N) := by
      rw [div_le_iff₀ hn]
      have hn' : (1 / (N : ℝ)) * N = 1 := one_div_mul_cancel hn.ne'
      linarith only [hn', congrArg (B * ·) hn',
        mul_nonneg (mul_nonneg hB h.entropy_nonneg) hn.le]
    _ = _ := by unfold r; field_simp

/-- Each summand is integrable without any separate moment assumption on F. -/
theorem integral_testSquare_eq {C : Configuration N → Configuration N}
    (hc : ∀ i, Measurable (fun V => C V i)) (hf : ∀ᵐ V ∂volume, 0 ≤ F V)
    (iF : Integrable F) (iq : Integrable (fun V => testSquare C V * F V)) :
    (∫ V, testSquare C V * F V) =
      ∑ i, ∫ V, F V * ((particleWeights V i)⁻¹ * ‖C V i‖ ^ 2) := by
  let A (i : Fin N) (V : Configuration N) := (particleWeights V i)⁻¹ * ‖C V i‖ ^ 2
  have ha (i : Fin N) (V : Configuration N) : 0 ≤ A i V :=
    mul_nonneg (inv_nonneg.mpr (particleWeights_pos V i).le) (sq_nonneg _)
  have hm (i : Fin N) : Measurable (A i) := by
    have hb : Continuous bracket := by unfold bracket; fun_prop
    simp only [A, particleWeights, weight, inv_inv]
    exact ((hb.measurable.comp (measurable_pi_apply i)).pow_const 3).mul ((hc i).norm.pow_const 2)
  have ia : ∀ i ∈ univ, Integrable (fun V => F V * A i V) := by
    intro i hi
    refine iq.mono' (iF.aestronglyMeasurable.mul (hm i).aestronglyMeasurable) ?_
    filter_upwards [hf] with V hv
    rw [Real.norm_of_nonneg (mul_nonneg hv (ha i V)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun j => A j V) (fun j _ => ha j V) hi) hv
  rw [← integral_finset_sum _ ia]
  exact integral_congr_ae (ae_of_all _ fun V => by dsimp only; rw [← mul_sum, mul_comm]; try rfl)

variable {f : Velocity → ℝ} {G H c M a D : ℝ}

/-- A choice of the constant in Lemma 5.11, depending on the scale D and
the a priori bounds, independent of the flux cutoff radius R. -/
def largeNumbersConstant (G H c M K D : ℝ) :=
  2 * K / squareTilt D * (1 + (M / c) * fixedPartitionBound (centeredFluxBound G H c M) D)

/-- Lemma 5.11 in integrated form with an explicit constant and integrability. -/
theorem FluxBounds.large_numbers (h : FluxBounds f G H) (e : ExponentialEnergy f c M)
    (s : SquareScale (centeredFluxBound G H c M) c M K a D)
    (hN : 0 < N) (hK : 0 < K) (hR : 0 < R)
    (hp : EntropyPair F (tensorDensity f))
    (hsupp : ∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy K N) :
    Integrable (fun V => testSquare (smallFluxTest f R) V * F V) ∧
    (∫ V, testSquare (smallFluxTest f R) V * F V) / N ≤
      largeNumbersConstant G H c M K D * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  have hD := s.scale_pos
  have hb : 0 < squareTilt D := by unfold squareTilt; positivity
  obtain ⟨iz, hz⟩ := h.smallFlux_partition e s hN hK hR
  exact hp.testSquare_estimate hN hK hR hb (h.measurable_smallFluxTest e.density_integrable R)
    hsupp iz hz

/-- Lemma 5.11 with the sum outside the integral as in the paper. The same
constant works for every particle count, every positive radius, and every
reference law and flux satisfying the displayed uniform bounds. -/
theorem law_of_large_numbers (hG : 0 ≤ G) (hH : 0 ≤ H) (hc : 0 < c) (hM : 0 < M) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (N : ℕ) (R : ℝ) (f : Velocity → ℝ) (F : Configuration N → ℝ),
        0 < N → 0 < R → FluxBounds f G H → ExponentialEnergy f c M →
        EntropyPair F (tensorDensity f) →
        (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy K N) →
        (∑ i, ∫ V, F V * ((particleWeights V i)⁻¹ * ‖smallFluxTest f R V i‖ ^ 2)) / N ≤
          C₀ * R * (normalizedEntropy F (tensorDensity f) + 1 / N) := by
  have hB : 0 < centeredFluxBound G H c M := by unfold centeredFluxBound; positivity
  obtain ⟨a, D, s⟩ := exists_squareScale hB hc hM hK
  refine ⟨largeNumbersConstant G H c M K D, ?_, ?_⟩
  · have hD := s.scale_pos
    have hZ := fixedPartitionBound_pos (centeredFluxBound G H c M) D
    unfold largeNumbersConstant squareTilt
    positivity
  intro N R f F hN hR h e hp hsupp
  obtain ⟨iq, hq⟩ := h.large_numbers e s hN hK hR hp hsupp
  rw [integral_testSquare_eq (h.measurable_smallFluxTest e.density_integrable R)
    hp.nonneg hp.integrable_left iq] at hq
  exact hq

end FengWangKac
