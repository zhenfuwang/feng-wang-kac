import FengWangKac.SharpSmoothTransportLine
import FengWangKac.SharpSmoothTransportOrder

/-!
# Contraction of powers of the centered density ratio

The weak Kac transport of the initial cost majorizes the final cost.
This uses existence for nonnegative data dominated by a radial weight
and the one-sided uniqueness theorem of the original project.
-/

noncomputable section
open Real MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {r t : ℝ} {F G X Y : Configuration N → ℝ}

def deviationCost (r : ℝ) (F G : Configuration N → ℝ) (V : Configuration N) :=
  |F V / G V - 1| ^ r * G V

theorem WeakTransport.deviation_le {Z : Configuration N → ℝ}
    (h : WeakTransport t F X) (k : WeakTransport t G Y)
    (m : WeakTransport t (deviationCost r F G) Z)
    (hn : 0 < N) (ht : 0 ≤ t) (hr : 1 < r) (hg : ∀ᵐ V ∂volume, 0 < G V) :
    deviationCost r X Y ≤ᵐ[volume] Z := by
  have hw (s : ℝ) (hs : |s| ≤ 1) := h.support k m hn ht
    (deviationSlope_cont hr s) (deviationOffset_cont hr s)
    (fun u => hg.mono fun V hv => deviation_support hr hv (F V) hs u)
  filter_upwards [hw 1 (by norm_num),hw (-1) (by norm_num),k.nonneg ht] with V h₁ h₂ hy
  refine deviation_of_support hr hy ?_
  intro s hs
  rcases hs with rfl | rfl
  · exact h₁
  exact h₂

theorem WeakTransport.deviation_contraction
    (h : WeakTransport t F X) (k : WeakTransport t G Y)
    (hn : 0 < N) (ht : 0 ≤ t) (hr : 1 < r) (hg : ∀ᵐ V ∂volume, 0 < G V)
    (hb : RadialInput (deviationCost r F G)) :
    Integrable (deviationCost r X Y) ∧
    (∫ V, deviationCost r X Y V) ≤ ∫ V, deviationCost r F G V := by
  obtain ⟨Z,m⟩ := hb.transport t
  have hw := h.deviation_le k m hn ht hr hg
  have hx := (h.integrable ht).aemeasurable
  have hy := (k.integrable ht).aemeasurable
  have hm : AEMeasurable (fun V => |X V / Y V - 1|) volume :=
    continuous_abs.measurable.comp_aemeasurable ((hx.div hy).sub aemeasurable_const)
  have ha : AEMeasurable (deviationCost r X Y) volume := (hm.pow_const r).mul hy
  have hi : Integrable (deviationCost r X Y) := by
    refine (m.integrable ht).mono' ha.aestronglyMeasurable ?_
    filter_upwards [hw,k.nonneg ht] with V hv hv'
    rw [Real.norm_of_nonneg (show 0 ≤ deviationCost r X Y V from
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hv')]
    exact hv
  exact ⟨hi,(integral_mono_ae hi (m.integrable ht) hw).trans_eq (m.mass ht)⟩

end FengWangKac.Sharp
