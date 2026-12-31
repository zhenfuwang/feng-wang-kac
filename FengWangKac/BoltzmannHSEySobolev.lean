import FengWangKac.BoltzmannHSEyCutoff

/-! # Localizing the sharp Sobolev estimate in velocity -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

theorem localRoot_bound (hf : LogSlice f c C a A L)
    (hk : ∀ w, ‖fderiv ℝ (mask v r) w‖ ≤ K/r) (w : Velocity) :
    energyDensity (localRoot v r f) w ≤
      2 * energyDensity (amplitude f) w + 2 * (K/r)^2 * f w := by
  have hd := (mask_smooth v r).differentiable (by simp)
  have ha := (amplitude_c1 hf).differentiable le_rfl
  have hh : ‖fderiv ℝ (localRoot v r f) w‖ ≤
      ‖fderiv ℝ (amplitude f) w‖ + ‖amplitude f w‖ * (K/r) := by
    rw [localRoot,fderiv_mul (hd w) (ha w)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (mask_unit v r w).1]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (mask_unit v r w).2)
      (mul_le_mul_of_nonneg_left (hk _) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [energyDensity,← amplitude_sq hf.density w]
  linarith only [sq_nonneg (‖fderiv ℝ (amplitude f) w‖ - ‖amplitude f w‖ * (K/r))]

theorem localRoot_energy (hf : LogSlice f c C a A L) (hr : 0 < r)
    (hk : ∀ w, ‖fderiv ℝ (mask v r) w‖ ≤ K/r) :
    (∫ w, energyDensity (localRoot v r f) w) ≤
      2 * (∫ w in closedBall v (4*r), energyDensity (amplitude f) w) +
        2 * (K/r)^2 * (∫ w in closedBall v (4*r), f w) := by
  let S := closedBall v (4*r)
  let G (w : Velocity) := 2 * energyDensity (amplitude f) w + 2 * (K/r)^2 * f w
  have hs : MeasurableSet S := measurableSet_closedBall
  have hi := (amplitude_energy_int hf).const_mul (2:ℝ)
  have hj := hf.density.integrable.const_mul (2*(K/r)^2)
  have hg : Integrable (S.indicator G) := (hi.add hj).indicator hs
  have he (w : Velocity) : energyDensity (localRoot v r f) w ≤ S.indicator G w := by
    by_cases hw : w ∈ S
    · rw [indicator_of_mem hw]
      exact localRoot_bound hf hk w
    rw [indicator_of_notMem hw,localRoot_zero f hr hw]
  have hm := ((localRoot_c1 hf v r).continuous_fderiv le_rfl).norm.pow 2
  have h : Integrable (energyDensity (localRoot v r f)) := by
    refine hg.mono' hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ energyDensity (localRoot v r f) w from sq_nonneg _)]
    exact he w
  refine (integral_mono h hg he).trans_eq ?_
  rw [integral_indicator hs]
  unfold G
  rw [integral_add hi.integrableOn hj.integrableOn,integral_const_mul,integral_const_mul]

theorem local_sobolev (hf : LogSlice f c C a A L) (hr : 0 < r)
    (hk : ∀ w, ‖fderiv ℝ (mask v r) w‖ ≤ K/r) :
    (∫ w in closedBall v r, f w^3) ≤ sobolevFactor^6 *
      (2 * (∫ w in closedBall v (4*r), energyDensity (amplitude f) w) +
        2 * (K/r)^2 * (∫ w in closedBall v (4*r), f w))^3 := by
  have hd := localRoot_c1 hf v r
  have hc := localRoot_compact f v hr
  have hi : Integrable (fun w => ‖localRoot v r f w‖^6) :=
    (hd.continuous.norm.pow 6).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall v (4*r))
        (by
          intro w hw
          by_contra hn
          apply hw
          simp [localRoot,mask_zero hr hn]))
  have he : (∫ w in closedBall v r, f w^3) =
      ∫ w in closedBall v r, ‖localRoot v r f w‖^6 := by
    refine setIntegral_congr_fun measurableSet_closedBall (fun w hw => ?_)
    rw [localRoot,Pi.mul_apply,mask_one hr hw,one_mul,amplitude_sixth hf.density]
  refine he.trans_le ((setIntegral_le_integral hi
    (ae_of_all _ fun w => pow_nonneg (norm_nonneg _) _)).trans ?_)
  refine (compact_sobolev hd hc).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (localRoot_energy hf hr hk) _

end FengWangKac.Boltzmann.Continuation.Critical
