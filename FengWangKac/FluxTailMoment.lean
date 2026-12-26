import FengWangKac.LargeNumbers

/-!
# Entropy control of the empirical velocity tail

This is the last step in Proposition 4.7. A single-particle exponential
tilt is first bounded by the full Gaussian moment of Section 3. The
product structure then removes the particle count from the logarithmic
term in the variational inequality.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ} {K L R θ : ℝ}

def velocityTailEnergy (R : ℝ) (v : Velocity) := if R < bracket v then bracket v ^ 2 else 0

def velocityTailSum (R : ℝ) (V : Configuration N) := ∑ i, velocityTailEnergy R (V i)

theorem velocityTailEnergy_nonneg (R : ℝ) (v : Velocity) : 0 ≤ velocityTailEnergy R v := by
  unfold velocityTailEnergy
  split <;> positivity

theorem velocityTailSum_nonneg (R : ℝ) (V : Configuration N) : 0 ≤ velocityTailSum R V :=
  sum_nonneg fun _ _ => velocityTailEnergy_nonneg _ _

theorem velocityTailSum_le (R : ℝ) (V : Configuration N) : velocityTailSum R V ≤ energy V := by
  apply sum_le_sum
  intro i _
  unfold velocityTailEnergy
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem velocityTailEnergy_measurable (R : ℝ) : Measurable (velocityTailEnergy R) := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hb.measurable)
    (hb.measurable.pow_const _) measurable_const

theorem velocityTailSum_integrable (h : EntropyPair F (tensorDensity f))
    (hs : Function.support F ⊆ lowEnergy K N) (R : ℝ) :
    Integrable (fun V => velocityTailSum R V * F V) := by
  have hm : Measurable (velocityTailSum (N := N) R) :=
    Finset.measurable_sum _ (fun i _ => (velocityTailEnergy_measurable R).comp (measurable_pi_apply i))
  refine (h.integrable_left.const_mul (K * N)).mono'
    (hm.aestronglyMeasurable.mul h.integrable_left.aestronglyMeasurable) ?_
  filter_upwards [h.nonneg] with V hv
  by_cases hz : F V = 0
  · simp [hz]
  rw [Real.norm_of_nonneg (mul_nonneg (velocityTailSum_nonneg R V) hv)]
  exact mul_le_mul_of_nonneg_right ((velocityTailSum_le R V).trans (hs hz)) hv

private def tailTilt (θ R : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  exp (θ * velocityTailEnergy R v) * f v

private theorem tailTilt_bounds (hθ : 0 < θ) (hR : 0 < R) (hi : Integrable f)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (hm : (∫ v, f v) = 1)
    (ht : Integrable (tiltedDensity (2 * θ) f)) :
    Integrable (tailTilt θ R f) ∧ 1 ≤ ∫ v, tailTilt θ R f v ∧
    (∫ v, tailTilt θ R f v) ≤
      1 + exp (-θ * R ^ 2) * ∫ v, tiltedDensity (2 * θ) f v := by
  have hbound : ∀ᵐ v ∂volume, f v ≤ tailTilt θ R f v ∧
      tailTilt θ R f v ≤ f v + exp (-θ * R ^ 2) * tiltedDensity (2 * θ) f v := by
    filter_upwards [hf] with v hv
    rw [tailTilt, tiltedDensity]
    constructor
    · exact le_mul_of_one_le_left hv
        (one_le_exp_iff.mpr (mul_nonneg hθ.le (velocityTailEnergy_nonneg R v)))
    unfold velocityTailEnergy
    split_ifs with h
    · refine le_add_of_nonneg_of_le hv ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hv
      have hb := pow_le_pow_left₀ hR.le h.le 2
      linarith [mul_le_mul_of_nonneg_left hb hθ.le]
    · rw [mul_zero, exp_zero, one_mul]
      exact le_add_of_nonneg_right (by positivity)
  have hu := hi.add (ht.const_mul (exp (-θ * R ^ 2)))
  have hti : Integrable (tailTilt θ R f) := by
    have hm' : Measurable (fun v => θ * velocityTailEnergy R v) := measurable_const.mul (velocityTailEnergy_measurable R)
    refine hu.mono' (hm'.exp.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [hbound, hf] with v hv hv'
    rw [Real.norm_of_nonneg (hv'.trans hv.1)]
    exact hv.2
  refine ⟨hti, hm ▸ ?_, ?_⟩
  · exact integral_mono_ae hi hti (hbound.mono fun _ hv => hv.1)
  · refine (integral_mono_ae hti hu (hbound.mono fun _ hv => hv.2)).trans_eq ?_
    rw [integral_add' hi (ht.const_mul _), integral_const_mul, hm]

/-- The averaged tail energy is controlled by the entropy per particle
and an exponentially small error. The support assumption is used only
to verify integrability under the evolving density. -/
theorem EntropyPair.velocity_tail_bound (h : EntropyPair F (tensorDensity f))
    (hN : 0 < N) (hs : Function.support F ⊆ lowEnergy K N) (hL : 0 < L)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (hm : (∫ v, f v) = 1)
    (hg : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L)) (hR : 0 < R) :
    (∫ V, velocityTailSum R V * F V) / N ≤
      (normalizedEntropy F (tensorDensity f) + gaussianMomentBound L *
        exp (-energyTilt L * R ^ 2)) / energyTilt L := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hθ : 0 < energyTilt L := by unfold energyTilt; positivity
  obtain ⟨ht, ht'⟩ := tiltedDensity_of_gaussian hL hi hf hg
  obtain ⟨hi', hp, hb⟩ := tailTilt_bounds hθ hR hi hf hm ht
  have heq : (fun V : Configuration N =>
      exp (energyTilt L * velocityTailSum R V) * tensorDensity f V) =
      tensorDensity (tailTilt (energyTilt L) R f) := by
    funext V
    simp only [velocityTailSum, tensorDensity, tailTilt, mul_sum, exp_sum, prod_mul_distrib]
  have hu := velocityTailSum_integrable h hs R
  have hu' : Integrable (fun V => energyTilt L * velocityTailSum R V * F V) := by
    simp_rw [mul_assoc]
    exact hu.const_mul _
  have hd := h.donsker_varadhan hN (u := fun V => energyTilt L * velocityTailSum R V)
    hu' (by rw [heq]; exact tensorDensity_integrable hi')
  rw [heq, integral_tensorDensity, log_pow] at hd
  simp_rw [mul_assoc (energyTilt L), integral_const_mul] at hd
  have hlog := log_le_sub_one_of_pos (zero_lt_one.trans_le hp)
  have hm' := mul_le_mul_of_nonneg_left ht' (exp_pos (-energyTilt L * R ^ 2)).le
  rw [div_le_div_iff₀ hn hθ]
  linarith only [hd, mul_le_mul_of_nonneg_left
    (show log (∫ v, tailTilt (energyTilt L) R f v) ≤ gaussianMomentBound L *
      exp (-energyTilt L * R ^ 2) by linarith only [hlog, hb, hm']) hn.le]

end FengWangKac
