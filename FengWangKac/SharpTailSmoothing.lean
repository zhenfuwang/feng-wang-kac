import FengWangKac.SharpTailEstimate
import FengWangKac.SharpSmoothPowerError

/-!
# The smoothing error in the power estimate

The exponential moment bound is used only under the product reference.
The entropy inequality transfers the error to the truncated tilt without
any independence assumption on the latter.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {P G : Configuration N → ℝ} {l L U H a b B K p C h : ℝ}
  {f : Velocity → ℝ} {A Y : Configuration N → Configuration N} {w : Configuration N → ℝ}

def smoothRate (h : ℝ) (f : Velocity → ℝ) (V : Configuration N) :=
  ∑ i, (meanDefect (smooth h f) (V i) + scalarError h f (V i))

def smoothTiltScale (a b U H C : ℝ) :=
  tiltScale (lowerScale a b) (upperScale a b) (2*U) (curvatureScale U H) C +
    (1 + errorMomentScale a b U H)

theorem Slice.smoothTiltScale_pos (d : Slice a b U H f) (hC : 0 < C) :
    0 < smoothTiltScale a b U H C := by
  have hv := tiltScale_pos (d.averaged zero_lt_one le_rfl).flux hC (lowerScale a b) (upperScale a b)
  exact add_pos_of_pos_of_nonneg hv (add_nonneg zero_le_one (errorMomentScale_nonneg _ _ _ _ d.upper))

theorem tilt_error (hn : 0 < N)
    (hQ : EntropyPair (truncatedTilt P G B p) G)
    (hi : Integrable (fun V => powerDefect A Y w p V * truncatedTilt P G B p V))
    {u z : Configuration N → ℝ} (hu : Continuous u) (he : ∀ V, z V = w V - u V)
    (hz : Integrable (fun V => exp (u V) * G V)) :
    Integrable (fun V => powerDefect A Y z p V * truncatedTilt P G B p V) ∧
    tiltDefect P G A Y z B p ≤ tiltDefect P G A Y w B p +
      (totalEntropy (truncatedTilt P G B p) G + log (∫ V, exp (u V) * G V)) := by
  have hu' := integrable_mul_lowEnergy hQ.integrable_left (tilt_support P G B p) hu
  have he' (V) : powerDefect A Y z p V * truncatedTilt P G B p V =
      powerDefect A Y w p V * truncatedTilt P G B p V + u V * truncatedTilt P G B p V := by
    rw [powerDefect,powerDefect,he]
    ring
  unfold tiltDefect
  simp_rw [he']
  rw [integral_add hi hu',totalEntropy_eq hn]
  exact ⟨hi.add'' hu',add_le_add le_rfl (hQ.donsker_varadhan hn hu' hz)⟩

theorem Slice.smooth_tilt_estimate (d : Slice a b U H f) (hn : 0 < N)
    (hh : 0 < h) (hh' : h ≤ 1) (hN : (N:ℝ) * h ^ 2 ≤ 1)
    (hP : PowerEnvelope l L P)
    (hG : PowerEnvelope l L (tensorDensity (N := N) (smooth h f)))
    (hl : 0 < l) (hL : 0 < L) (hp : 1 ≤ p) (hq : p ≤ powerMax l L)
    (hK : powerThreshold l L ≤ K) (hB : 2 * K ≤ B)
    (hs : HasWeakScore P A) (hi : Integrable (dissipationDensity P A))
    (hC : 0 ≤ C) (hd : StaticTiltBound (smooth h f) N (2*K) C) :
    let g := smooth h f
    let G := tensorDensity (N := N) g
    Integrable (fun V => powerDefect (shiftScore g A) (productScore g) (smoothRate h f) p V *
      truncatedTilt P G B p V) ∧
    tiltDefect P G (shiftScore g A) (productScore g) (smoothRate h f) B p ≤
      tiltCost P G (shiftScore g A) B p / 4 +
      smoothTiltScale a b U H C * (totalEntropy (truncatedTilt P G B p) G + 1) := by
  intro g G
  have d' := d.averaged hh hh'
  have h₀ := d'.tilt_estimate hn hP hG hl hL hp hq hK hB hs hi hC hd
  have hK' := (powerThreshold_pos hl L).trans_le hK
  have ht := power_tail_bounds hl hL hP hG hn hp hq hK (by linarith : K ≤ B)
  have hQ := hP.tilt_entropyPair hG hl hL ht.pos
  have hj := hP.tiltCost_integrable hG hl hL hn hs hi d'.flux ht.pos
  have hD := hP.tiltDefect_integrable hG hn d'.profile d'.lower d'.upper d'.regular d'.flux
    hs ht.pos hj
  let u := fun V : Configuration N => (-1:ℝ) * ∑ i, scalarError h f (V i)
  have hu : Continuous u := continuous_const.mul (continuous_finset_sum _ fun i _ =>
    (d.scalar_continuous hh hh').comp (continuous_apply i))
  have he (V : Configuration N) : smoothRate h f V = meanRate g V - u V := by
    simp [smoothRate,meanRate,Finset.sum_add_distrib,g,u]
  obtain ⟨hz,hz'⟩ := d.power_error hh hh' hN (-1) (by norm_num)
  obtain ⟨hv,hv'⟩ := tilt_error hn hQ hD hu he hz
  refine ⟨hv,hv'.trans ?_⟩
  have hE : 0 ≤ totalEntropy (truncatedTilt P G B p) G := by
    rw [totalEntropy_eq hn]
    exact mul_nonneg (Nat.cast_nonneg _) hQ.entropy_nonneg
  have he' : totalEntropy (truncatedTilt P G B p) G + errorMomentScale a b U H ≤
      (1 + errorMomentScale a b U H) * (totalEntropy (truncatedTilt P G B p) G + 1) := by
    linarith only [mul_nonneg (errorMomentScale_nonneg a b U H d.upper) hE]
  rw [smoothTiltScale,add_mul,← add_assoc (tiltCost _ _ _ _ _ / 4)]
  exact add_le_add h₀ ((add_le_add le_rfl hz').trans he')

end FengWangKac.Sharp
