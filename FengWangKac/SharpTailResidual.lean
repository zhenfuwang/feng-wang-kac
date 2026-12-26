import FengWangKac.SharpTailIntegrability

/-!
# Localizing the defect minus a quarter of the collision cost

Keeping both terms together preserves the coefficient of the cost.
The remaining tail contribution decays exponentially in N.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L U H a b B K p p₀ : ℝ}
  {f : Velocity → ℝ} {A : Configuration N → Configuration N}

private theorem residual_le (hn : 0 < N) (hK : 0 < K)
    (hm : 0 < tiltMass P G K B p) (hq : 0 ≤ᵐ[volume] truncatedTilt P G B p)
    (hf : GaussianProfile a b f) (ha : 0 < a) (hb : 0 < b) (hd : FluxBounds f U H)
    (A : Configuration N → Configuration N) :
    let D := powerDefect (shiftScore f A) (productScore f) (meanRate f) p
    let Q := truncatedTilt P G B p
    let R := cutoffTilt P G K B p
    let Y := cutoffScore f A K p
    ∀ᵐ V ∂volume, D V * Q V - tiltCostDensity P G (shiftScore f A) B p V / 4 ≤
      tiltMass P G K B p * (D V * R V - N * dissipationDensity R Y V / 4) +
      tailErrorScale a b U H * (lowEnergy K N)ᶜ.indicator (fun W => (1 + energy W) ^ 2 * Q W) V := by
  intro D Q R Y
  have hn' : (N : ℝ) ≠ 0 := by positivity
  filter_upwards [hq] with V hv
  let J := collisionForm V (p • shiftScore f A V)
  let r := tiltRoot K V ^ 2
  let c := tailErrorScale a b U H
  have hr := tiltRoot_range K V
  have hc := tailErrorScale_nonneg hd a b
  have hm' : tiltMass P G K B p * R V = r * Q V := mul_div_cancel₀ _ hm.ne'
  have he : N * dissipationDensity R Y V = J * R V := by
    unfold dissipationDensity Y
    rw [cutoffScore_collision,mul_div_cancel₀ _ hn']
  rw [he,tiltCostDensity]
  have hdiff : D V * Q V - J * Q V / 4 -
      tiltMass P G K B p * (D V * R V - J * R V / 4) =
      (1 - r) * ((D V - J / 4) * Q V) := by
    linear_combination (J / 4 - D V) * hm'
  change D V * Q V - J * Q V / 4 ≤ _
  apply sub_le_iff_le_add'.mp
  rw [hdiff]
  by_cases hx : V ∈ lowEnergy K N
  · have hr' : r = 1 := by simp [r,tiltRoot_one hK hn hx]
    rw [hr',sub_self,zero_mul,indicator_of_notMem (show V ∉ (lowEnergy K N)ᶜ from fun h => h hx),mul_zero]
  rw [indicator_of_mem (mem_compl hx)]
  have hu : D V - J / 4 ≤ c * (1 + energy V) ^ 2 := by
    exact sub_le_iff_le_add'.mpr ((le_abs_self _).trans
      (powerDefect_abs hn hf ha hb hd _ _ _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hv)
    (sub_nonneg.mpr hr.2)).trans ?_
  rw [mul_assoc c]
  exact mul_le_of_le_one_left (mul_nonneg hc (mul_nonneg (sq_nonneg _) hv))
    (sub_le_self _ hr.1)

theorem PowerTailBounds.defect_localize (ht : PowerTailBounds P G K B p p₀)
    (hP : PowerEnvelope l L P) (hG : PowerEnvelope l L G)
    (hn : 0 < N) (hK : 0 < K) (hm : 0 < tiltMass P G K B p)
    (hf : GaussianProfile a b f) (ha : 0 < a) (hb : 0 < b)
    (hc : ContDiff ℝ (1+1) f) (hd : FluxBounds f U H)
    (hs : HasWeakScore P A)
    (hi : Integrable (tiltCostDensity P G (shiftScore f A) B p))
    (hF : EntropyPair (cutoffTilt P G K B p) (tensorDensity f))
    (hy : HasWeakRelativeScore (cutoffTilt P G K B p) f (cutoffScore f A K p)) :
    tiltDefect P G (shiftScore f A) (productScore f) (meanRate f) B p -
      tiltCost P G (shiftScore f A) B p / 4 ≤
    tiltMass P G K B p * (N * integratedFluxDefect (cutoffTilt P G K B p)
      (cutoffScore f A K p) (collisionFlux f) (meanFlux f) -
        N * dissipation (cutoffTilt P G K B p) (cutoffScore f A K p) / 4) +
      tailErrorScale a b U H * (4 * exp (-2 * (N:ℝ))) := by
  have hu := hP.tiltDefect_integrable hG hn hf ha hb hc hd hs ht.pos hi
  have hv := ims_weighted_integrable hu K
  have hw := cutoffTilt_dissipation (K := K) f hi
  have hh := (tilt_energy_integrable ht.pos).indicator (measurableSet_lowEnergy (K := K)).compl
  have he := integral_mono_ae (hu.sub' (hi.div_const 4))
    (((hv.sub' ((hw.const_mul (N:ℝ)).div_const 4)).const_mul _).add'' (hh.const_mul _))
    (residual_le hn hK hm (hP.tilt_nonneg hG ht.pos) hf ha hb hd A)
  rw [integral_sub hu (hi.div_const _),integral_div,
    integral_add ((hv.sub' ((hw.const_mul (N:ℝ)).div_const 4)).const_mul _) (hh.const_mul _),
    integral_const_mul,integral_sub hv ((hw.const_mul _).div_const _),integral_div,
    integral_const_mul,integral_const_mul,integral_indicator measurableSet_lowEnergy.compl,
    cutoff_powerDefect_integral hn hf ha hb hc hd hF (cutoffTilt_support P G hK hn B p) hy] at he
  exact he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (ht.tilt_tail hP hG) (tailErrorScale_nonneg hd a b)))

end FengWangKac.Sharp
