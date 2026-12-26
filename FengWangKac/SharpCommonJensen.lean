import FengWangKac.SharpCommonFirst
import FengWangKac.SharpSmoothTransportLine

/-!
# Jensen's inequality for signed first responses

A supporting line at a rational slope transfers through the signed
comparison theorem. Taking the closure gives all real slopes. An extra
nonnegative term in the target denominator is harmless.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.Common

variable {n : ℕ} {hn : 1 ≤ n} {F G H : Configuration n → ℝ} {t r : ℝ}
  {f g k s : Velocity → ℝ}

theorem First.support (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (h : First hn t F f) (j : First hn t G g) (m : First hn t H k)
    (hline : ∀ u V, a u * F V - b u * G V ≤ H V) :
    ∀ᵐ v ∂volume, ∀ u, a u * f v - b u * g v ≤ k v := by
  have hq (u : ℚ) : ∀ᵐ v ∂volume, a u * f v - b u * g v ≤ k v :=
    ((h.scale (a u)).sub (j.scale (b u))).mono m (ae_of_all _ (hline u))
  filter_upwards [ae_all_iff.mpr hq] with v hv u
  refine Rat.denseRange_cast.induction_on u ?_ hv
  exact isClosed_le ((ha.mul continuous_const).sub (hb.mul continuous_const)) continuous_const

theorem offset_le (hr : 1 < r) (s u : ℝ) : deviationSlope r s u ≤ deviationOffset r s u := by
  have hh := sub_pos.mpr hr
  exact le_add_of_nonneg_right (by positivity)

theorem centered_add (x : ℝ) {y : ℝ} (hy : 0 < y) : (x+y)/y-1 = x/y := by
  rw [add_div,div_self hy.ne',add_sub_cancel_right]

theorem First.power_dominance (h : First hn t F f) (j : First hn t G g)
    (m : First hn t (fun V => |F V / G V| ^ r * G V) k)
    (hr : 1 < r) (hG : ∀ V, 0 < G V) (hs : ∀ v, 0 < s v)
    (hsg : ∀ v, g v ≤ s v) : ∀ᵐ v ∂volume, |f v / s v|^r * s v ≤ k v := by
  have hu (σ : ℝ) (hσ : |σ| ≤ 1) := (h.add j).support _ _
    (deviationSlope_cont hr σ) (deviationOffset_cont hr σ) j m
    (fun u V => by
      have hx := deviation_support hr (hG V) (F V + G V) hσ u
      rw [centered_add _ (hG V)] at hx
      exact hx)
  filter_upwards [hu 1 (by norm_num),hu (-1) (by norm_num)] with v h₁ h₂
  rw [← centered_add (f v) (hs v)]
  apply deviation_of_support hr (hs v).le
  intro σ hσ u
  have hd := mul_le_mul_of_nonneg_right (offset_le hr σ u) (sub_nonneg.mpr (hsg v))
  rcases hσ with rfl|rfl
  · linarith only [hd,h₁ u]
  linarith only [hd,h₂ u]

theorem First.power_estimate (h : First hn t F f) (j : First hn t G g)
    (hr : 1 < r) (hG : ∀ V, 0 < G V) (hs : ∀ v, 0 < s v)
    (hsg : ∀ v, g v ≤ s v) (hc : Continuous s)
    (hi : RadialInput (fun V => |F V / G V|^r * G V)) :
    Integrable (fun v => |f v/s v|^r * s v) ∧
    (∫ v, |f v/s v|^r * s v) ≤ ∫ V, |F V/G V|^r * G V := by
  obtain ⟨Z,hZ⟩ := hi.transport t
  have hm : First hn t (fun V => |F V/G V|^r * G V) (oneVelocity hn Z) :=
    ⟨h.time,Z,hZ.signed,Filter.EventuallyEq.rfl⟩
  have hw := h.power_dominance j hm hr hG hs hsg
  have hu : Integrable (fun v => |f v/s v|^r * s v) := by
    have hm' := continuous_abs.measurable.comp_aemeasurable
      (h.integrable.aemeasurable.div hc.aemeasurable)
    refine hm.integrable.mono' (((hm'.pow_const r).mul hc.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [hw] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hs v).le)]
    exact hv
  exact ⟨hu,(integral_mono_ae hu hm.integrable hw).trans_eq
    ((one_data hn (hZ.integrable h.time)).2.trans (hZ.mass h.time))⟩

end FengWangKac.Sharp.Common
