import FengWangKac.LandauUpper

/-!
# Differentiation with a moving singularity

The inverse-square singularity in the derivative of the Coulomb matrix
moves with the velocity. To pass to the limit it suffices that the moving
majorant converge almost everywhere and have constant integral.
-/

noncomputable section

open MeasureTheory Real Metric Set Filter
open scoped Topology

namespace FengWangKac

/-- A majorant with fixed integral may move with the base point. Apply
ordinary dominated convergence to the minimum of its value at the limit
and its excess over the remainder. -/
theorem integral_zero_of_moving_bound (R Z : Velocity → Velocity → ℝ) (v : Velocity)
    (hR : ∀ x, Integrable (R x)) (hZ : ∀ x, Integrable (Z x))
    (hmass : ∀ x, (∫ w, Z x w) = ∫ w, Z v w)
    (hle : ∀ x, ∀ᵐ w ∂volume, 0 ≤ R x w ∧ R x w ≤ Z x w)
    (hlim : ∀ᵐ w ∂volume, Tendsto (fun x => R x w) (𝓝 v) (𝓝 0))
    (hcont : ∀ᵐ w ∂volume, ContinuousAt (fun x => Z x w) v) :
    Tendsto (fun x => ∫ w, R x w) (𝓝 v) (𝓝 0) := by
  let T (x w : Velocity) := min (Z x w - R x w) (Z v w)
  have hT (x) : Integrable (T x) := ((hZ x).sub (hR x)).inf (hZ v)
  have hlimT : Tendsto (fun x => ∫ w, T x w) (𝓝 v) (𝓝 (∫ w, Z v w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (Z v)
    · exact Eventually.of_forall fun x => (hT x).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      filter_upwards [hle x, hle v] with w hx hv
      rw [Real.norm_of_nonneg (le_min (sub_nonneg.mpr hx.2) (hv.1.trans hv.2) : 0 ≤ T x w)]
      exact min_le_right _ _
    · exact hZ v
    · filter_upwards [hlim, hcont] with w hw hc
      simpa [T] using (hc.tendsto.sub hw).min (tendsto_const_nhds (x := Z v w))
  have hs := (tendsto_const_nhds (x := ∫ w, Z v w)).sub hlimT
  rw [sub_self] at hs
  refine squeeze_zero (fun x => integral_nonneg_of_ae ((hle x).mono fun _ hw => hw.1))
    (fun x => ?_) hs
  have hi : (∫ w, T x w) ≤ ∫ w, Z x w - R x w :=
    integral_mono (hT x) ((hZ x).sub (hR x)) fun _ => min_le_left _ _
  rw [integral_sub (hZ x) (hR x), hmass x] at hi
  exact le_sub_comm.mp hi

/-- A form of differentiation under the integral allowing an integrable
Lipschitz majorant with a translated singularity. -/
theorem hasFDerivAt_integral_moving_bound
    (F Z : Velocity → Velocity → ℝ) (D : Velocity → Velocity →L[ℝ] ℝ) (v : Velocity)
    (hF : ∀ x, Integrable (F x)) (hD : Integrable D)
    (hd : ∀ᵐ w ∂volume, HasFDerivAt (fun x => F x w) (D w) v)
    (hZ : ∀ x, Integrable (Z x)) (hmass : ∀ x, (∫ w, Z x w) = ∫ w, Z v w)
    (hZ₀ : ∀ x, ∀ᵐ w ∂volume, 0 ≤ Z x w)
    (hle : ∀ x, ∀ᵐ w ∂volume, ‖F x w - F v w‖ ≤ Z x w * ‖x - v‖)
    (hcont : ∀ᵐ w ∂volume, ContinuousAt (fun x => Z x w) v) :
    HasFDerivAt (fun x => ∫ w, F x w) (∫ w, D w) v := by
  let R (x w : Velocity) := ‖x - v‖⁻¹ * ‖F x w - F v w - D w (x - v)‖
  have hi (x) := ((hF x).sub (hF v)).sub (hD.apply_continuousLinearMap (x - v))
  have hlim : Tendsto (fun x => ∫ w, R x w) (𝓝 v) (𝓝 0) := by
    apply integral_zero_of_moving_bound R (fun x w => Z x w + ‖D w‖) v
    · exact fun x => (hi x).norm.const_mul _
    · exact fun x => (hZ x).add hD.norm
    · intro x
      rw [integral_add (hZ x) hD.norm, integral_add (hZ v) hD.norm, hmass x]
    · intro x
      filter_upwards [hZ₀ x, hle x] with w hw he
      unfold R
      refine ⟨by positivity, ?_⟩
      rw [← div_eq_inv_mul]
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add he ((D w).le_opNorm _))
    · exact hd.mono fun _ hw => hasFDerivAt_iff_tendsto.mp hw
    · exact hcont.mono fun _ hw => hw.add continuousAt_const
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero (fun _ => by positivity) (fun x => ?_) hlim
  unfold R
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [ContinuousLinearMap.integral_apply hD]
  have he : ∫ w, F x w - F v w - D w (x - v) =
      (∫ w, F x w) - (∫ w, F v w) - ∫ w, D w (x - v) := by
    rw [integral_sub, integral_sub (hF x) (hF v)]
    · exact (hF x).sub (hF v)
    · exact hD.apply_continuousLinearMap _
  rw [← he]
  exact norm_integral_le_integral_norm _

/-- Away from a null set comprising the collision point and unit sphere,
the envelope is continuous in its observation velocity. -/
theorem ae_continuousAt_fluxEnvelope (a : ℝ) (v : Velocity) :
    ∀ᵐ w ∂volume, ContinuousAt (fun x => fluxEnvelope a x w) v := by
  have hs : ∀ᵐ w ∂volume, w ∉ sphere v 1 := by
    rw [ae_iff]
    simpa using Measure.addHaar_sphere (volume : Measure Velocity) v 1
  filter_upwards [hs, ae_velocity_ne v] with w hw hne
  have hd : ‖v - w‖ ≠ 1 := by simpa [mem_sphere, dist_eq_norm, norm_sub_rev w v] using hw
  have hc : ContinuousAt (fun x => ‖x - w‖) v := (continuousAt_id.sub continuousAt_const).norm
  apply continuousAt_const.add
  rcases hd.lt_or_gt with h | h
  · refine ((hc.pow 2).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))).congr ?_
    filter_upwards [hc.eventually (gt_mem_nhds h)] with x hx
    exact (indicator_of_mem (by simpa using le_of_lt hx : x - w ∈ closedBall 0 1) (fun z => (‖z‖ ^ 2)⁻¹)).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hc.eventually (lt_mem_nhds h)] with x hx
    exact (indicator_of_notMem (by simpa using not_le.mpr hx : x - w ∉ closedBall 0 1) _).symm

end FengWangKac
